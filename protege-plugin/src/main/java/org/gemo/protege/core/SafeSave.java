package org.gemo.protege.core;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.AtomicMoveNotSupportedException;
import java.nio.file.FileAlreadyExistsException;
import java.nio.file.Files;
import java.nio.file.LinkOption;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.nio.file.StandardCopyOption;
import java.nio.file.attribute.BasicFileAttributes;
import java.util.ArrayList;
import java.util.Collection;
import java.util.List;
import java.util.Objects;

import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;

/**
 * Saving a result ("Save as...") without destroying a source document or another program's
 * file: the local files of the ontologies (the active ontology, its imports, every ontology open
 * in Protégé; for a jar: document, the archive) are recorded with their file identities, and a
 * result is never written over one of them (the same file under any name: hard or symbolic links
 * included). A document that may be a local file whose path is not known (e.g. a file URL with a
 * host) makes every existing file refused. The file is written next to its destination and then
 * published: under a name that was free when the user chose it only if it is still free (a hard
 * link, which never replaces a file), over an existing file only if it is still the file whose
 * replacement the user confirmed (same identity, size and modification time), so that a failed
 * write leaves the destination as it was and a file created or changed meanwhile by another
 * program is not replaced.
 */
public final class SafeSave {

    /**
     * A local document: its path (null: a document that may be a local file whose path is not
     * known), its document IRI, and its file identity when it was recorded (may be null).
     */
    public static final class Document {
        public final Path path;
        public final String iri;
        final Object key;

        Document(Path path, String iri, Object key) {
            this.path = path;
            this.iri = iri;
            this.key = key;
        }

        /** The path, or the IRI of a document whose path is not known. */
        public String describe() {
            return path != null ? path.toString() : iri + " (a document whose local file is not known)";
        }
    }

    /** What the user confirmed to replace: an existing file (identity, size, modification time). */
    public static final class FileState {
        final Object key;
        final long size;
        final Object modified;

        FileState(Object key, long size, Object modified) {
            this.key = key;
            this.size = size;
            this.modified = modified;
        }

        @Override
        public boolean equals(Object o) {
            if (!(o instanceof FileState)) {
                return false;
            }
            FileState s = (FileState) o;
            return Objects.equals(key, s.key) && size == s.size && Objects.equals(modified, s.modified);
        }

        @Override
        public int hashCode() {
            return Objects.hash(key, size, modified);
        }
    }

    private SafeSave() {
    }

    /** The local files of the ontologies' documents, with their identities now (see localFile). */
    public static List<Document> documents(OWLOntologyManager man, Collection<OWLOntology> ontologies) {
        List<Document> docs = new ArrayList<>();
        for (OWLOntology o : ontologies) {
            IRI doc;
            try {
                doc = man.getOntologyDocumentIRI(o);
            } catch (RuntimeException e) {
                continue;   // (an ontology no longer managed)
            }
            if (doc == null) {
                continue;
            }
            Path p;
            try {
                p = localFile(doc);
            } catch (IllegalArgumentException e) {
                docs.add(new Document(null, doc.toString(), null));
                continue;
            }
            if (p != null) {
                docs.add(new Document(p, doc.toString(), key(p)));
            }
        }
        return docs;
    }

    /**
     * The local file of an ontology document as the OWL API reads it through java.net.URL (the
     * rules of GemoTools.localFile): a file URL without a host or with the host localhost or ~
     * (its decoded path, without query or fragment), and the archive of a jar: URL whose archive
     * URL is such a file URL (the JDK opens the decoded path and query of the archive URL).
     * null: not a local file (http, ...). IllegalArgumentException: a document that may be a
     * local file whose path is not known (a file URL with another host, a malformed URL, a path
     * of another file system).
     */
    static Path localFile(IRI doc) {
        String scheme = doc.getScheme();
        if (scheme == null) {
            throw new IllegalArgumentException("no scheme");
        }
        if (scheme.equalsIgnoreCase("jar")) {
            java.net.URL archive;
            try {
                java.net.URLConnection c = new java.net.URL(doc.toString()).openConnection();   // not connected yet
                archive = ((java.net.JarURLConnection) c).getJarFileURL();
            } catch (IOException | ClassCastException | IllegalArgumentException e) {
                throw new IllegalArgumentException("jar URL: " + e);
            }
            if (!archive.getProtocol().equalsIgnoreCase("file")) {
                return localFile(IRI.create(archive.toString()));
            }
            String host = archive.getHost();
            if (host != null && !host.isEmpty() && !host.equalsIgnoreCase("localhost") && !host.equals("~")) {
                throw new IllegalArgumentException("jar URL of an archive with the host " + host);
            }
            if (archive.getFile().isEmpty()) {
                throw new IllegalArgumentException("jar URL without an archive path");
            }
            return path(new java.io.File(percentDecode(archive.getFile())).getAbsolutePath());
        }
        if (!scheme.equalsIgnoreCase("file")) {
            return null;
        }
        java.net.URI uri = doc.toURI();   // IllegalArgumentException if malformed
        String host = uri.getHost() != null ? uri.getHost() : uri.getRawAuthority();
        if (host != null && !host.isEmpty() && !host.equalsIgnoreCase("localhost") && !host.equals("~")) {
            throw new IllegalArgumentException("file URL with the host " + host);
        }
        if (uri.getPath() == null || uri.getPath().isEmpty()) {
            throw new IllegalArgumentException("file URL without a path");
        }
        try {   // the path alone (no host, query or fragment)
            return path(new java.io.File(new java.net.URI("file", null, uri.getPath(), null)).getAbsolutePath());
        } catch (java.net.URISyntaxException e) {
            throw new IllegalArgumentException(e);
        }
    }

    private static Path path(String p) {
        try {
            return Paths.get(p);
        } catch (RuntimeException e) {   // not a path of this file system
            throw new IllegalArgumentException(e);
        }
    }

    /** The JDK's decoding of a file URL path (see GemoTools.percentDecode). */
    static String percentDecode(String s) {
        if (s.indexOf('%') < 0) {
            return s;
        }
        StringBuilder out = new StringBuilder(s.length());
        int i = 0;
        while (i < s.length()) {
            if (s.charAt(i) != '%') {
                out.append(s.charAt(i++));
                continue;
            }
            ByteArrayOutputStream bytes = new ByteArrayOutputStream();
            while (i < s.length() && s.charAt(i) == '%') {
                if (i + 2 >= s.length()) {
                    throw new IllegalArgumentException("malformed escape in " + s);
                }
                int hi = Character.digit(s.charAt(i + 1), 16), lo = Character.digit(s.charAt(i + 2), 16);
                if (hi < 0 || lo < 0) {
                    throw new IllegalArgumentException("malformed escape in " + s);
                }
                bytes.write(hi * 16 + lo);
                i += 3;
            }
            try {
                out.append(StandardCharsets.UTF_8.newDecoder()
                        .onMalformedInput(java.nio.charset.CodingErrorAction.REPORT)
                        .onUnmappableCharacter(java.nio.charset.CodingErrorAction.REPORT)
                        .decode(java.nio.ByteBuffer.wrap(bytes.toByteArray())));
            } catch (java.nio.charset.CharacterCodingException e) {
                throw new IllegalArgumentException("malformed escape in " + s);
            }
        }
        return out.toString();
    }

    /** The file identity of an existing file (following links), or null. */
    static Object key(Path p) {
        try {
            return Files.readAttributes(p, BasicFileAttributes.class).fileKey();
        } catch (IOException | RuntimeException e) {
            return null;
        }
    }

    /**
     * The source document that the file target is (the same file now, or the same identity as
     * when the document was recorded), or null if it is none of them (or does not exist). If
     * target exists and a document's local file is not known, that document (it may be target).
     */
    public static Document sourceDocument(Path target, Collection<Document> documents) {
        if (!Files.exists(target)) {
            return null;
        }
        Object key = key(target);
        for (Document d : documents) {
            if (d.path == null) {
                return d;
            }
            if (key != null && Objects.equals(key, d.key)) {
                return d;
            }
            try {
                if (Files.exists(d.path) && Files.isSameFile(target, d.path)) {
                    return d;
                }
            } catch (IOException | RuntimeException e) {
                // cannot compare: keep looking
            }
        }
        return null;
    }

    /** The state of the file target (the name itself, a symbolic link is not followed), or null if there is none. */
    public static FileState state(Path target) {
        try {
            BasicFileAttributes a = Files.readAttributes(target, BasicFileAttributes.class, LinkOption.NOFOLLOW_LINKS);
            return new FileState(a.fileKey(), a.size(), a.lastModifiedTime());
        } catch (IOException | RuntimeException e) {
            return null;
        }
    }

    /**
     * Writes data to target: into a new file next to it, then published. confirmed: the state
     * (see state) of the existing file whose replacement the user confirmed, or null if target
     * did not exist then. IOException if target is one of the documents (checked again just
     * before publishing), was created (confirmed null) or changed (else) meanwhile, or cannot be
     * written.
     */
    public static void write(Path target, byte[] data, Collection<Document> documents, FileState confirmed)
            throws IOException {
        Path dir = target.toAbsolutePath().getParent();
        Path tmp = Files.createTempFile(dir, ".gemo-save-", ".tmp");
        try {
            Files.write(tmp, data);
            Document d = sourceDocument(target, documents);
            if (d != null) {
                throw new IOException(target + " is the source document " + d.describe() + "; it is not overwritten");
            }
            FileState now = state(target);
            if (now == null) {
                publishNew(tmp, target);
            } else if (confirmed == null) {
                throw new IOException(target + " was created by another program meanwhile; it is not overwritten");
            } else if (!now.equals(confirmed)) {
                throw new IOException(target + " was changed after its replacement was confirmed; it is not overwritten");
            } else {
                try {
                    Files.move(tmp, target, StandardCopyOption.REPLACE_EXISTING, StandardCopyOption.ATOMIC_MOVE);
                } catch (AtomicMoveNotSupportedException e) {
                    Files.move(tmp, target, StandardCopyOption.REPLACE_EXISTING);
                }
            }
        } finally {
            Files.deleteIfExists(tmp);
        }
    }

    /**
     * Publishes tmp under the free name target: a hard link, which never replaces a file; without
     * hard links (e.g. FAT) a move without REPLACE_EXISTING (no file is replaced on Windows;
     * elsewhere only one created at the very moment of the move could be).
     */
    private static void publishNew(Path tmp, Path target) throws IOException {
        try {
            Files.createLink(target, tmp);
            return;
        } catch (FileAlreadyExistsException e) {
            throw new IOException(target + " was created by another program meanwhile; it is not overwritten");
        } catch (IOException | UnsupportedOperationException | SecurityException e) {
            // no hard links here
        }
        try {
            Files.move(tmp, target);
        } catch (FileAlreadyExistsException e) {
            throw new IOException(target + " was created by another program meanwhile; it is not overwritten");
        }
    }

    /** Whether target names an existing file (a symbolic link counts, also a dangling one). */
    public static boolean exists(Path target) {
        return Files.exists(target, LinkOption.NOFOLLOW_LINKS);
    }
}
