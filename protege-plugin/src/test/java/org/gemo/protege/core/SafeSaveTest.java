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
                    () -> SafeSave.write(target, "x".getBytes(StandardCharsets.UTF_8)));
        }
        // moved away after the job: still recognised by its identity
        Path moved = dir.resolve("moved.owl");
        Files.move(child, moved);
        assertNotNull(SafeSave.sourceDocument(moved, docs));
        assertEquals(rootText, read(root));
        assertEquals(childText, read(moved));

        // a new file is written
        Path other = dir.resolve("gmStar.owl");
        assertNull(SafeSave.sourceDocument(other, docs));
        SafeSave.write(other, "result".getBytes(StandardCharsets.UTF_8));
        assertEquals("result", read(other));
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
                () -> SafeSave.write(jar, "x".getBytes(StandardCharsets.UTF_8)));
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
                () -> SafeSave.write(existing, "x".getBytes(StandardCharsets.UTF_8)));
        assertEquals("keep", read(existing));
        Path fresh = dir.resolve("fresh.owl");
        SafeSave.write(fresh, "new".getBytes(StandardCharsets.UTF_8));
        assertEquals("new", read(fresh));
    }

    /**
     * Round 7 (io#5, io#6, io#19): an existing file is never replaced (a replacement could not be
     * bound to the file confirmed: another program could replace or change it until the moment
     * of the replacement), a dangling symbolic link included.
     */
    @Test
    void existingFilesAreNeverReplaced(@TempDir Path dir) throws Exception {
        Path target = dir.resolve("results.owl");
        Files.write(target, "other program".getBytes(StandardCharsets.UTF_8));
        assertThrows(IOException.class, () -> SafeSave.write(target, "x".getBytes(StandardCharsets.UTF_8)));
        assertEquals("other program", read(target));
        Path link = dir.resolve("link.owl");
        Files.createSymbolicLink(link, dir.resolve("missing.owl"));
        assertTrue(SafeSave.exists(link));
        assertNotNull(SafeSave.sourceDocument(link, java.util.Collections.singletonList(
                new SafeSave.Document(null, "file://server/share/o.owl", null))));
        assertThrows(IOException.class, () -> SafeSave.write(link, "x".getBytes(StandardCharsets.UTF_8)));
        assertTrue(Files.isSymbolicLink(link) && !Files.exists(dir.resolve("missing.owl")));
        Path fresh = dir.resolve("fresh.owl");
        SafeSave.write(fresh, "result".getBytes(StandardCharsets.UTF_8));
        assertEquals("result", read(fresh));
        try (java.util.stream.Stream<Path> s = Files.list(dir)) {
            assertEquals(0, s.filter(p -> p.getFileName().toString().startsWith(".gemo-save-")).count());
        }
    }
}
