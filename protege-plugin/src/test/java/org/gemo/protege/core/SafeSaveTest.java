package org.gemo.protege.core;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.zip.ZipEntry;
import java.util.zip.ZipOutputStream;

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
            assertThrows(IOException.class,
                    () -> SafeSave.write(target, "x".getBytes(StandardCharsets.UTF_8), docs, SafeSave.state(target)));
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
        SafeSave.write(other, "result".getBytes(StandardCharsets.UTF_8), docs, null);
        assertEquals("result", read(other));
        SafeSave.write(other, "again".getBytes(StandardCharsets.UTF_8), docs, SafeSave.state(other));
        assertEquals("again", read(other));
        try (java.util.stream.Stream<Path> s = Files.list(dir)) {
            assertEquals(0, s.filter(p -> p.getFileName().toString().startsWith(".gemo-save-")).count());
        }
    }

    /** Round 6 (io#4): the archive of a jar: import is a source document. */
    @Test
    void neverOverwritesTheArchiveOfAJarImport(@TempDir Path dir) throws Exception {
        Path jar = dir.resolve("base.jar");
        try (ZipOutputStream z = new ZipOutputStream(Files.newOutputStream(jar))) {
            z.putNextEntry(new ZipEntry("child.owl"));
            z.write("Ontology(<urn:child>\n SubClassOf(<urn:A> <urn:B>)\n)\n".getBytes(StandardCharsets.UTF_8));
            z.closeEntry();
        }
        byte[] archive = Files.readAllBytes(jar);
        Path root = dir.resolve("root.owl");
        Files.write(root, ("Ontology(<urn:root>\n Import(<jar:" + jar.toUri() + "!/child.owl>)\n)\n")
                .getBytes(StandardCharsets.UTF_8));
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        OWLOntology ont = man.loadOntologyFromOntologyDocument(root.toFile());
        List<SafeSave.Document> docs = SafeSave.documents(man, ont.getImportsClosure());
        assertNotNull(SafeSave.sourceDocument(jar, docs));
        assertThrows(IOException.class,
                () -> SafeSave.write(jar, "x".getBytes(StandardCharsets.UTF_8), docs, SafeSave.state(jar)));
        assertTrue(java.util.Arrays.equals(archive, Files.readAllBytes(jar)));
    }

    /** Round 6 (io#4): a document that may be a local file at an unknown path refuses every existing file. */
    @Test
    void unknownLocalDocumentRefusesExistingFiles(@TempDir Path dir) throws Exception {
        assertThrows(IllegalArgumentException.class,
                () -> SafeSave.localFile(org.semanticweb.owlapi.model.IRI.create("file://server/share/o.owl")));
        List<SafeSave.Document> docs = java.util.Collections.singletonList(
                new SafeSave.Document(null, "file://server/share/o.owl", null));
        Path existing = dir.resolve("existing.owl");
        Files.write(existing, "keep".getBytes(StandardCharsets.UTF_8));
        assertNotNull(SafeSave.sourceDocument(existing, docs));
        assertThrows(IOException.class,
                () -> SafeSave.write(existing, "x".getBytes(StandardCharsets.UTF_8), docs, SafeSave.state(existing)));
        assertEquals("keep", read(existing));
        Path fresh = dir.resolve("fresh.owl");
        SafeSave.write(fresh, "new".getBytes(StandardCharsets.UTF_8), docs, null);
        assertEquals("new", read(fresh));
    }

    /** Round 6 (io#5): a file created or changed after the overwrite check is not replaced. */
    @Test
    void fileCreatedOrChangedAfterTheCheckIsNotReplaced(@TempDir Path dir) throws Exception {
        List<SafeSave.Document> none = java.util.Collections.emptyList();
        Path target = dir.resolve("results.owl");
        SafeSave.FileState confirmed = SafeSave.state(target);   // absent when the user chose it
        assertNull(confirmed);
        Files.write(target, "other program".getBytes(StandardCharsets.UTF_8));   // created meanwhile
        assertThrows(IOException.class,
                () -> SafeSave.write(target, "x".getBytes(StandardCharsets.UTF_8), none, confirmed));
        assertEquals("other program", read(target));

        SafeSave.FileState seen = SafeSave.state(target);   // the user confirms replacing this file
        Files.write(target, "changed by another program".getBytes(StandardCharsets.UTF_8));
        assertThrows(IOException.class,
                () -> SafeSave.write(target, "x".getBytes(StandardCharsets.UTF_8), none, seen));
        assertEquals("changed by another program", read(target));

        SafeSave.write(target, "result".getBytes(StandardCharsets.UTF_8), none, SafeSave.state(target));
        assertEquals("result", read(target));
        try (java.util.stream.Stream<Path> s = Files.list(dir)) {
            assertEquals(0, s.filter(p -> p.getFileName().toString().startsWith(".gemo-save-")).count());
        }
    }
}
