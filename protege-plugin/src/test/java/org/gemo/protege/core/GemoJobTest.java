package org.gemo.protege.core;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.nio.file.attribute.PosixFilePermissions;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.List;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;

class GemoJobTest {

    /** A stand-in for the Python interpreter: writes the files that {@code python -m gemo} writes. */
    private static Path fakePython(Path dir, String status, int exit) throws Exception {
        Path script = dir.resolve("fake-python");
        String body = "#!/bin/sh\n"
                + "out=''; dm=''; summary=''\n"
                + "while [ $# -gt 0 ]; do case \"$1\" in\n"
                + "  --output) out=\"$2\"; shift;; --deductive-module) dm=\"$2\"; shift;;\n"
                + "  --summary) summary=\"$2\"; shift;; esac; shift; done\n"
                + "echo 'gemo: running'\n"
                + "[ -n \"$out\" ] && echo 'Ontology()' > \"$out\"\n"
                + "[ -n \"$dm\" ] && echo 'Ontology()' > \"$dm\"\n"
                + "echo '{\"status\": \"" + status + "\", \"gm_star\": {\"clauses\": 1}}' > \"$summary\"\n"
                + "exit " + exit + "\n";
        Files.write(script, body.getBytes(StandardCharsets.UTF_8));
        Files.setPosixFilePermissions(script, PosixFilePermissions.fromString("rwxr-xr-x"));
        return script;
    }

    @Test
    void collectsTheResultFiles(@TempDir Path dir) throws Exception {
        assumeTrue(!System.getProperty("os.name").toLowerCase().contains("win"));
        GemoSettings s = new GemoSettings();
        s.python = fakePython(dir, "ok", 0).toString();
        Path out = Files.createDirectories(dir.resolve("out"));
        List<String> lines = new ArrayList<>();
        GemoJob.GemoResult r = new GemoJob(s).runFiles(dir.resolve("o.owl"), dir.resolve("s.txt"), out,
                line -> lines.add(line));
        assertTrue(r.ok());
        assertNotNull(r.gmStar);
        assertNotNull(r.dm);
        assertNull(r.gm);
        assertEquals(1L, r.summary.get("gm_star.clauses"));
        assertTrue(lines.contains("gemo: running"));
    }

    @Test
    void reportsTheStatusOfAFailedRun(@TempDir Path dir) throws Exception {
        assumeTrue(!System.getProperty("os.name").toLowerCase().contains("win"));
        GemoSettings s = new GemoSettings();
        s.python = fakePython(dir, "timeout", 3).toString();
        Path out = Files.createDirectories(dir.resolve("out"));
        GemoJob.GemoResult r = new GemoJob(s).runFiles(dir.resolve("o.owl"), dir.resolve("s.txt"), out, line -> { });
        assertEquals("timeout", r.status());
        assertFalse(r.ok());
        assertEquals(3, r.exitCode);
    }

    @Test
    void neverReportsTheResultsOfAnEarlierRun(@TempDir Path dir) throws Exception {
        assumeTrue(!System.getProperty("os.name").toLowerCase().contains("win"));
        Path out = Files.createDirectories(dir.resolve("out"));
        GemoSettings ok = new GemoSettings();
        ok.python = fakePython(dir, "ok", 0).toString();
        assertTrue(new GemoJob(ok).runFiles(dir.resolve("o.owl"), dir.resolve("s.txt"), out, line -> { }).ok());
        // a second run in the same directory whose interpreter writes nothing and fails
        Path failing = dir.resolve("failing-python");
        Files.write(failing, "#!/bin/sh\nexit 2\n".getBytes(StandardCharsets.UTF_8));
        Files.setPosixFilePermissions(failing, PosixFilePermissions.fromString("rwxr-xr-x"));
        GemoSettings bad = new GemoSettings();
        bad.python = failing.toString();
        GemoJob.GemoResult r = new GemoJob(bad).runFiles(dir.resolve("o.owl"), dir.resolve("s.txt"), out, line -> { });
        assertFalse(r.ok());
        assertNull(r.gmStar);
        assertEquals("error (exit code 2)", r.status());
    }

    @Test
    void aRunWithoutSummaryIsNotOk(@TempDir Path dir) throws Exception {
        assumeTrue(!System.getProperty("os.name").toLowerCase().contains("win"));
        Path quiet = dir.resolve("quiet-python");
        Files.write(quiet, "#!/bin/sh\necho Python 3\nexit 0\n".getBytes(StandardCharsets.UTF_8));
        Files.setPosixFilePermissions(quiet, PosixFilePermissions.fromString("rwxr-xr-x"));
        GemoSettings s = new GemoSettings();
        s.python = quiet.toString();
        Path out = Files.createDirectories(dir.resolve("out"));
        GemoJob.GemoResult r = new GemoJob(s).runFiles(dir.resolve("o.owl"), dir.resolve("s.txt"), out, line -> { });
        assertFalse(r.ok());
        assertEquals("error (no summary written)", r.status());
    }

    @Test
    void aCancelBeforeTheProcessStartsIsKept(@TempDir Path dir) throws Exception {
        assumeTrue(!System.getProperty("os.name").toLowerCase().contains("win"));
        GemoSettings s = new GemoSettings();
        s.python = fakePython(dir, "ok", 0).toString();
        Path out = Files.createDirectories(dir.resolve("out"));
        GemoJob job = new GemoJob(s);
        job.cancel();
        GemoJob.GemoResult r = job.runFiles(dir.resolve("o.owl"), dir.resolve("s.txt"), out, line -> { });
        assertEquals("cancelled", r.status());
        assertFalse(r.ok());
        assertFalse(Files.exists(out.resolve(GemoCommand.SUMMARY)));
    }

    @Test
    void exportsLogicalAxiomsOfTheImportsClosure(@TempDir Path dir) throws Exception {
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        OWLDataFactory df = man.getOWLDataFactory();
        OWLOntology o = man.createOntology(IRI.create("http://x"));
        OWLClass a = df.getOWLClass(IRI.create("http://x#A"));
        OWLClass b = df.getOWLClass(IRI.create("http://x#B"));
        man.addAxiom(o, df.getOWLSubClassOfAxiom(a, b,
                Collections.singleton(df.getOWLAnnotation(df.getRDFSComment(), df.getOWLLiteral("a comment")))));
        Path target = dir.resolve("o.owl");
        GemoJob.exportOntology(o, target);
        String text = new String(Files.readAllBytes(target), StandardCharsets.UTF_8);
        assertTrue(text.contains("SubClassOf(<http://x#A> <http://x#B>)"), text);
        assertFalse(text.contains("a comment"));
    }

    /**
     * End-to-end run of the real GeMo on Example 8 of the paper. Enabled when the system property
     * or environment variable GEMO_E2E_PYTHON names a Python interpreter that has GeMo's
     * dependencies (halp, func_timeout); the GeMo checkout is the parent of this project.
     */
    @Test
    void realGemoOnPaperExample8(@TempDir Path dir) throws Exception {
        String python = System.getProperty("GEMO_E2E_PYTHON", System.getenv("GEMO_E2E_PYTHON"));
        assumeTrue(python != null && !python.isEmpty(), "GEMO_E2E_PYTHON not set");
        Path home = Paths.get(System.getProperty("gemo.plugin.basedir", ".")).toAbsolutePath().getParent();
        GemoSettings s = new GemoSettings();
        s.python = python;
        s.gemoHome = home.toString();
        s.timeoutSeconds = 300;
        Path out = Files.createDirectories(dir.resolve("out"));
        GemoJob.GemoResult r = new GemoJob(s).runFiles(home.resolve("examples/paper_example8.owl"),
                home.resolve("examples/paper_example8.sig"), out, line -> { });
        assertTrue(r.ok(), r.status());
        String gm = new String(Files.readAllBytes(r.gmStar), StandardCharsets.UTF_8);
        assertTrue(gm.contains("ObjectAllValuesFrom(<r> owl:Nothing)"), gm);
        assertTrue(Arrays.asList("ObjectIntersectionOf(<A> <A1>)", "ObjectIntersectionOf(<A1> <A>)").stream()
                .anyMatch(gm::contains), gm);
    }
}
