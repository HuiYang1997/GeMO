package org.gemo.protege.core;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.FileAlreadyExistsException;
import java.nio.file.Files;
import java.nio.file.LinkOption;
import java.nio.file.Path;
import java.nio.file.Paths;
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
 * file: a result is only ever written to a new file. It is written to a private file next to its
 * destination and published under the destination's name only if that name is still free: a hard
 * link, which never replaces a file, or where no hard link can be made (e.g. FAT) a copy that
 * creates the file only if the name is free (Files.copy without REPLACE_EXISTING). An existing
 * file (also a symbolic link, a dangling one included) is never replaced: no replacement could be
 * bound to the file whose replacement the user confirmed (another program may replace it, or
 * change it keeping its size and time, until the very moment of the replacement). The local files
 * of the ontologies (the active ontology, its imports, every ontology open in Protégé; for a jar:
 * document, the archive) are recorded with their file identities, so that the user can be told
 * which document a chosen file is (sourceDocument; the same file under any name: hard or symbolic
 * links included).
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
        if (!exists(target)) {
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

    /**
     * Writes data to the new file target: into a private file next to it, then published under
     * its name only if that is still free (see the class). IOException if target exists (also a
     * symbolic link, a dangling one included) or was created meanwhile, or cannot be written;
     * nothing is left behind then.
     */
    public static void write(Path target, byte[] data) throws IOException {
        if (exists(target)) {
            throw new IOException(target + " exists; it is not overwritten (choose a new file)");
        }
        Path dir = target.toAbsolutePath().getParent();
        Path tmp = Files.createTempFile(dir, ".gemo-save-", ".tmp");
        try {
            Files.write(tmp, data);
            try {
                Files.createLink(target, tmp);
            } catch (FileAlreadyExistsException e) {
                throw new IOException(target + " was created by another program meanwhile; it is not overwritten");
            } catch (IOException | UnsupportedOperationException | SecurityException e) {
                // no hard link here: a copy, which creates target only if the name is free
                // (O_EXCL; on Windows CopyFileEx failing if it exists) and removes it if it fails
                try {
                    Files.copy(tmp, target);
                } catch (FileAlreadyExistsException e2) {
                    throw new IOException(target + " was created by another program meanwhile; it is not overwritten");
                }
            }
        } finally {
            Files.deleteIfExists(tmp);
        }
    }

    /** Whether target names an existing file (a symbolic link counts, also a dangling one). */
    public static boolean exists(Path target) {
        return Files.exists(target, LinkOption.NOFOLLOW_LINKS);
    }
}
