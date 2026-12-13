package org.gemo.protege.core;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;

/** io-api-plugin#14 (round 5): "Save as..." over the active ontology or one of its imports. */
class SafeSaveTest {

    private static String read(Path p) throws IOException {
        return new String(Files.readAllBytes(p), StandardCharsets.UTF_8);
    }

    @Test
    void neverOverwritesASourceDocumentUnderAnyName(@TempDir Path dir) throws Exception {
        Path child = dir.resolve("child.owl");
        Files.write(child, "Ontology(<urn:child>\n SubClassOf(<urn:X> <urn:B>)\n)\n".getBytes(StandardCharsets.UTF_8));
        Path root = dir.resolve("root.owl");
        Files.write(root, ("Ontology(<urn:root>\n Import(<" + child.toUri() + ">)\n SubClassOf(<urn:A> <urn:X>)\n)\n")
                .getBytes(StandardCharsets.UTF_8));
        String rootText = read(root), childText = read(child);
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        OWLOntology ont = man.loadOntologyFromOntologyDocument(root.toFile());
        List<SafeSave.Document> docs = SafeSave.documents(man, ont.getImportsClosure());
        assertEquals(2, docs.size());

        Path link = dir.resolve("link.owl");
        Files.createLink(link, root);
        Path symlink = dir.resolve("symlink.owl");
        Files.createSymbolicLink(symlink, child);
        for (Path target : new Path[] {root, child, link, symlink, dir.resolve(".").resolve("root.owl")}) {
            assertNotNull(SafeSave.sourceDocument(target, docs), target.toString());
            assertThrows(IOException.class, () -> SafeSave.write(target, "x".getBytes(StandardCharsets.UTF_8), docs));
        }
        // moved away after the job: still recognised by its identity
        Path moved = dir.resolve("moved.owl");
        Files.move(child, moved);
        assertNotNull(SafeSave.sourceDocument(moved, docs));
        assertEquals(rootText, read(root));
        assertEquals(childText, read(moved));

        // another file is written (replaced as a whole)
        Path other = dir.resolve("gmStar.owl");
        assertNull(SafeSave.sourceDocument(other, docs));
        SafeSave.write(other, "result".getBytes(StandardCharsets.UTF_8), docs);
        assertEquals("result", read(other));
        SafeSave.write(other, "again".getBytes(StandardCharsets.UTF_8), docs);
        assertEquals("again", read(other));
        try (java.util.stream.Stream<Path> s = Files.list(dir)) {
            assertEquals(0, s.filter(p -> p.getFileName().toString().startsWith(".gemo-save-")).count());
        }
    }
}
