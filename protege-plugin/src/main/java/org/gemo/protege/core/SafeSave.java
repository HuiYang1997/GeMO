package org.gemo.protege.core;

import java.io.IOException;
import java.nio.file.AtomicMoveNotSupportedException;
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
 * Saving a result ("Save as...") without destroying a source document: the local files of the
 * ontologies (the active ontology, its imports, every ontology open in Protégé) are recorded
 * with their file identities, and a result is never written over one of them (the same file
 * under any name: hard or symbolic links included). The file is written next to its destination
 * and then moved onto it, so that a failed write leaves the destination as it was.
 */
public final class SafeSave {

    /** A local document: its path and its file identity when it was recorded (may be null). */
    public static final class Document {
        public final Path path;
        final Object key;

        Document(Path path, Object key) {
            this.path = path;
            this.key = key;
        }
    }

    private SafeSave() {
    }

    /** The local files (file: document IRIs) of the ontologies, with their identities now. */
    public static List<Document> documents(OWLOntologyManager man, Collection<OWLOntology> ontologies) {
        List<Document> docs = new ArrayList<>();
        for (OWLOntology o : ontologies) {
            IRI doc;
            try {
                doc = man.getOntologyDocumentIRI(o);
            } catch (RuntimeException e) {
                continue;   // (an ontology no longer managed)
            }
            if (doc == null || !"file".equalsIgnoreCase(doc.getScheme())) {
                continue;
            }
            try {
                Path p = Paths.get(doc.toURI());
                docs.add(new Document(p, key(p)));
            } catch (RuntimeException e) {
                // not a path of this file system
            }
        }
        return docs;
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
     * when the document was recorded), or null if it is none of them (or does not exist).
     */
    public static Document sourceDocument(Path target, Collection<Document> documents) {
        if (!Files.exists(target)) {
            return null;
        }
        Object key = key(target);
        for (Document d : documents) {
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
     * Writes data to target: into a new file next to it, then moved onto it (atomically where
     * the file system can). IOException if target is one of the documents (checked again just
     * before the move) or cannot be written.
     */
    public static void write(Path target, byte[] data, Collection<Document> documents) throws IOException {
        Path dir = target.toAbsolutePath().getParent();
        Path tmp = Files.createTempFile(dir, ".gemo-save-", ".tmp");
        try {
            Files.write(tmp, data);
            Document d = sourceDocument(target, documents);
            if (d != null) {
                throw new IOException(target + " is the source document " + d.path + "; it is not overwritten");
            }
            try {
                Files.move(tmp, target, StandardCopyOption.REPLACE_EXISTING, StandardCopyOption.ATOMIC_MOVE);
            } catch (AtomicMoveNotSupportedException e) {
                Files.move(tmp, target, StandardCopyOption.REPLACE_EXISTING);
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
