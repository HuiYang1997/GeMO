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
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;

class GemoJobTest {

    /** A stand-in for the Python interpreter: writes the files that {@code python -m gemo} writes. */
    private static Path fakePython(Path dir, String status, int exit) throws Exception {
        return fakePython(dir, "fake-python", status, exit, "");
    }

    /** {@code extra} is shell code run after the first output line, before the files are written. */
    private static Path fakePython(Path dir, String name, String status, int exit, String extra) throws Exception {
        Path script = dir.resolve(name);
        String body = "#!/bin/sh\n"
                + "ont=\"$3\"; sig=\"$4\"; out=''; dm=''; summary=''\n"
                + "[ -f \"$ont\" ] && [ -f \"$sig\" ] || { echo \"missing input $ont $sig\"; exit 4; }\n"
                + "case \"$TMPDIR\" in /*) ;; *) echo \"relative TMPDIR $TMPDIR\"; exit 5;; esac\n"
                + "[ -d \"$TMPDIR\" ] || { echo \"no TMPDIR $TMPDIR\"; exit 5; }\n"
                + "while [ $# -gt 0 ]; do case \"$1\" in\n"
                + "  --output) out=\"$2\"; shift;; --deductive-module) dm=\"$2\"; shift;;\n"
                + "  --summary) summary=\"$2\"; shift;; esac; shift; done\n"
                + "echo 'gemo: running'\n"
                + extra + "\n"
                + "[ -n \"$out\" ] && echo \"Ontology() # $ont\" > \"$out\"\n"
                + "[ -n \"$dm\" ] && echo 'Ontology()' > \"$dm\"\n"
                + "echo '{\"status\": \"" + status + "\", \"gm_star\": {\"clauses\": 1}}' > \"$summary\"\n"
                + "exit " + exit + "\n";
        Files.write(script, body.getBytes(StandardCharsets.UTF_8));
        Files.setPosixFilePermissions(script, PosixFilePermissions.fromString("rwxr-xr-x"));
        return script;
    }

    private static Path ont(Path dir) throws Exception {
        return file(dir.resolve("o.owl"), "Ontology()\n");
    }

    private static Path sig(Path dir) throws Exception {
        return file(dir.resolve("s.txt"), "urn:A\n\n");
    }

    private static Path file(Path p, String text) throws Exception {
        Files.createDirectories(p.toAbsolutePath().getParent());
        Files.write(p, text.getBytes(StandardCharsets.UTF_8));
        return p;
    }

    private static boolean unix() {
        return !System.getProperty("os.name").toLowerCase().contains("win");
    }

    @Test
    void collectsTheResultFiles(@TempDir Path dir) throws Exception {
        assumeTrue(!System.getProperty("os.name").toLowerCase().contains("win"));
        GemoSettings s = new GemoSettings();
        s.python = fakePython(dir, "ok", 0).toString();
        Path out = Files.createDirectories(dir.resolve("out"));
        List<String> lines = new ArrayList<>();
        GemoJob.GemoResult r = new GemoJob(s).runFiles(ont(dir), sig(dir), out,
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
        GemoJob.GemoResult r = new GemoJob(s).runFiles(ont(dir), sig(dir), out, line -> { });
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
        assertTrue(new GemoJob(ok).runFiles(ont(dir), sig(dir), out, line -> { }).ok());
        // a second run in the same directory whose interpreter writes nothing and fails
        Path failing = dir.resolve("failing-python");
        Files.write(failing, "#!/bin/sh\nexit 2\n".getBytes(StandardCharsets.UTF_8));
        Files.setPosixFilePermissions(failing, PosixFilePermissions.fromString("rwxr-xr-x"));
        GemoSettings bad = new GemoSettings();
        bad.python = failing.toString();
        GemoJob.GemoResult r = new GemoJob(bad).runFiles(ont(dir), sig(dir), out, line -> { });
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
        GemoJob.GemoResult r = new GemoJob(s).runFiles(ont(dir), sig(dir), out, line -> { });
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
        GemoJob.GemoResult r = job.runFiles(ont(dir), sig(dir), out, line -> { });
        assertEquals("cancelled", r.status());
        assertFalse(r.ok());
        assertFalse(Files.exists(out.resolve(GemoCommand.SUMMARY)));
    }

    @Test
    void inputsInTheOutputDirectoryAreNeverDeleted(@TempDir Path dir) throws Exception {
        assumeTrue(unix());
        GemoSettings s = new GemoSettings();
        s.python = fakePython(dir, "ok", 0).toString();
        Path out = Files.createDirectories(dir.resolve("out"));
        // inputs named like GeMo's output files, in the output directory
        Path ont = file(out.resolve(GemoCommand.GM), "Ontology()\n");
        Path sig = file(out.resolve(GemoCommand.SUMMARY), "urn:A\n\n");
        Path other = file(out.resolve(GemoCommand.GM_STAR), "not mine\n");
        List<String> lines = new ArrayList<>();
        GemoJob.GemoResult r = new GemoJob(s).runFiles(ont, sig, out, lines::add);
        assertTrue(r.ok(), r.status() + " " + lines);
        assertEquals("Ontology()\n", new String(Files.readAllBytes(ont), StandardCharsets.UTF_8));
        assertEquals("urn:A\n\n", new String(Files.readAllBytes(sig), StandardCharsets.UTF_8));
        assertEquals("not mine\n", new String(Files.readAllBytes(other), StandardCharsets.UTF_8));
        assertTrue(r.gmStar.startsWith(r.outputDir) && r.outputDir.getParent().equals(out), r.gmStar.toString());
    }

    @Test
    void concurrentJobsSharingTheOutputDirectoryDoNotInterfere(@TempDir Path dir) throws Exception {
        assumeTrue(unix());
        GemoSettings s = new GemoSettings();
        s.python = fakePython(dir, "slow-python", "ok", 0, "sleep 1").toString();
        Path out = Files.createDirectories(dir.resolve("out"));
        Path sig = sig(dir);
        Path ont1 = file(dir.resolve("o1.owl"), "Ontology()\n");
        Path ont2 = file(dir.resolve("o2.owl"), "Ontology()\n");
        java.util.concurrent.ExecutorService pool = java.util.concurrent.Executors.newFixedThreadPool(2);
        try {
            java.util.concurrent.Future<GemoJob.GemoResult> f1 =
                    pool.submit(() -> new GemoJob(s).runFiles(ont1, sig, out, line -> { }));
            java.util.concurrent.Future<GemoJob.GemoResult> f2 =
                    pool.submit(() -> new GemoJob(s).runFiles(ont2, sig, out, line -> { }));
            GemoJob.GemoResult r1 = f1.get();
            GemoJob.GemoResult r2 = f2.get();
            assertTrue(r1.ok() && r2.ok());
            assertTrue(new String(Files.readAllBytes(r1.gmStar), StandardCharsets.UTF_8).contains(ont1.toString()));
            assertTrue(new String(Files.readAllBytes(r2.gmStar), StandardCharsets.UTF_8).contains(ont2.toString()));
        } finally {
            pool.shutdownNow();
        }
    }

    @Test
    void relativePathsAreResolvedAgainstTheCurrentDirectory(@TempDir Path dir) throws Exception {
        assumeTrue(unix());
        GemoSettings s = new GemoSettings();
        s.python = fakePython(dir, "ok", 0).toString();
        Path base = Files.createDirectories(Paths.get("target"));
        Path rel = Files.createTempDirectory(base, "gemo-rel-");
        try {
            assertFalse(rel.isAbsolute());
            Path out = rel.resolve("out");
            List<String> lines = new ArrayList<>();
            GemoJob.GemoResult r = new GemoJob(s).runFiles(ont(rel), sig(rel), out, lines::add);
            assertTrue(r.ok(), r.status() + " " + lines);
            assertTrue(r.gmStar.isAbsolute());
            assertTrue(new String(Files.readAllBytes(r.gmStar), StandardCharsets.UTF_8)
                    .contains(rel.resolve("o.owl").toAbsolutePath().toString()));
            // the temporary directory of the run is removed with the run
            assertFalse(Files.exists(r.outputDir.resolve("tmp")));
        } finally {
            GemoJob.deleteQuietly(rel);
        }
    }

    @Test
    void aCancelAcceptedWhileTheResultsAreCollectedIsKept(@TempDir Path dir) throws Exception {
        assumeTrue(unix());
        GemoSettings s = new GemoSettings();
        s.python = fakePython(dir, "ok", 0).toString();
        Path out = Files.createDirectories(dir.resolve("out"));
        GemoJob job = new GemoJob(s);
        boolean[] accepted = new boolean[1];
        // this line is logged after the process has exited, before the results are collected
        GemoJob.GemoResult r = job.runFiles(ont(dir), sig(dir), out, line -> {
            if (line.startsWith("[plugin] GeMo exited")) {
                accepted[0] = job.cancel();
            }
        });
        assertTrue(accepted[0]);
        assertEquals("cancelled", r.status());
        assertFalse(r.ok());
        assertNull(r.gmStar);
        assertNull(r.summary);
    }

    @Test
    void aCancelAfterCompletionIsRefused(@TempDir Path dir) throws Exception {
        assumeTrue(unix());
        GemoSettings s = new GemoSettings();
        s.python = fakePython(dir, "ok", 0).toString();
        Path out = Files.createDirectories(dir.resolve("out"));
        GemoJob job = new GemoJob(s);
        GemoJob.GemoResult r = job.runFiles(ont(dir), sig(dir), out, line -> { });
        assertFalse(job.cancel());
        assertTrue(r.ok());
    }

    @Test
    void theSummaryOfACancelledRunIsNotParsed(@TempDir Path dir) throws Exception {
        assumeTrue(unix());
        // writes an incomplete summary, then works until it is killed
        Path py = dir.resolve("partial-python");
        Files.write(py, ("#!/bin/sh\nwhile [ $# -gt 0 ]; do [ \"$1\" = --summary ] && s=\"$2\"; shift; done\n"
                + "printf '{\"status\": ' > \"$s\"\necho written\nsleep 30\n").getBytes(StandardCharsets.UTF_8));
        Files.setPosixFilePermissions(py, PosixFilePermissions.fromString("rwxr-xr-x"));
        GemoSettings s = new GemoSettings();
        s.python = py.toString();
        Path out = Files.createDirectories(dir.resolve("out"));
        GemoJob job = new GemoJob(s);
        long t0 = System.nanoTime();
        GemoJob.GemoResult r = job.runFiles(ont(dir), sig(dir), out, line -> {
            if (line.equals("written")) {
                job.cancel();
            }
        });
        assertEquals("cancelled", r.status());
        assertNull(r.summary);
        assertTrue(System.nanoTime() - t0 < 20_000_000_000L);
    }

    @Test
    void anUnreadableSummaryIsReported(@TempDir Path dir) throws Exception {
        assumeTrue(unix());
        GemoSettings s = new GemoSettings();
        s.python = fakePython(dir, "bad-python", "ok", 0, "").toString();
        // the fake writes {"status": "ok", ...}; break it after the fact
        String broken = "#!/bin/sh\nwhile [ $# -gt 0 ]; do [ \"$1\" = --summary ] && s=\"$2\"; shift; done\n"
                + "printf '{\"status\": ' > \"$s\"\n";
        Files.write(Paths.get(s.python), broken.getBytes(StandardCharsets.UTF_8));
        Path out = Files.createDirectories(dir.resolve("out"));
        GemoJob.GemoResult r = new GemoJob(s).runFiles(ont(dir), sig(dir), out, line -> { });
        assertFalse(r.ok());
        assertEquals("error (unreadable summary)", r.status());
    }

    @Test
    void aJobRunsOnlyOnce(@TempDir Path dir) throws Exception {
        assumeTrue(unix());
        GemoSettings s = new GemoSettings();
        s.python = fakePython(dir, "ok", 0).toString();
        Path out = Files.createDirectories(dir.resolve("out"));
        GemoJob job = new GemoJob(s);
        assertTrue(job.runFiles(ont(dir), sig(dir), out, line -> { }).ok());
        org.junit.jupiter.api.Assertions.assertThrows(IllegalStateException.class,
                () -> job.runFiles(ont(dir), sig(dir), out, line -> { }));
    }

    @Test
    void exportsTheLogicalAxiomsOfTheImportsClosureWithTheirAnnotations(@TempDir Path dir) throws Exception {
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        OWLDataFactory df = man.getOWLDataFactory();
        OWLOntology o = man.createOntology(IRI.create("http://x"));
        OWLOntology imported = man.createOntology(IRI.create("http://y"));
        man.applyChange(new org.semanticweb.owlapi.model.AddImport(o,
                df.getOWLImportsDeclaration(IRI.create("http://y"))));
        OWLClass a = df.getOWLClass(IRI.create("http://x#A"));
        OWLClass b = df.getOWLClass(IRI.create("http://x#B"));
        OWLClass c = df.getOWLClass(IRI.create("http://y#C"));
        org.semanticweb.owlapi.model.OWLAnnotationProperty note =
                df.getOWLAnnotationProperty(IRI.create("urn:note"));
        OWLAxiom ab = df.getOWLSubClassOfAxiom(a, b, Collections.singleton(
                df.getOWLAnnotation(df.getRDFSComment(), df.getOWLLiteral("a comment"))));
        // two variants of one inclusion that differ only in their annotations
        OWLAxiom bc1 = df.getOWLSubClassOfAxiom(b, c, Collections.singleton(
                df.getOWLAnnotation(note, df.getOWLLiteral("source-1"))));
        OWLAxiom bc2 = df.getOWLSubClassOfAxiom(b, c, Collections.singleton(
                df.getOWLAnnotation(note, df.getOWLLiteral("source-2"))));
        man.addAxiom(o, ab);
        man.addAxiom(imported, bc1);
        man.addAxiom(imported, bc2);
        man.addAxiom(o, df.getOWLDeclarationAxiom(a));
        man.addAxiom(o, df.getOWLAnnotationAssertionAxiom(df.getRDFSLabel(), a.getIRI(), df.getOWLLiteral("label A")));
        Path target = dir.resolve("o.owl");
        GemoJob.exportOntology(o, target);
        OWLOntology back = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(target.toFile());
        assertEquals(new java.util.HashSet<>(Arrays.asList(ab, bc1, bc2)), back.getLogicalAxioms());
        assertTrue(back.containsAxiom(df.getOWLDeclarationAxiom(a)));
        assertFalse(new String(Files.readAllBytes(target), StandardCharsets.UTF_8).contains("label A"));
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

    /**
     * End-to-end: the deductive module consists of axioms of the active ontology exactly as they
     * are there, annotations included, and can be loaded as an ontology (as "Open as new
     * ontology" does). Enabled like {@link #realGemoOnPaperExample8}.
     */
    @Test
    void realGemoKeepsTheAnnotationsOfDmAxioms(@TempDir Path dir) throws Exception {
        String python = System.getProperty("GEMO_E2E_PYTHON", System.getenv("GEMO_E2E_PYTHON"));
        assumeTrue(python != null && !python.isEmpty(), "GEMO_E2E_PYTHON not set");
        Path home = Paths.get(System.getProperty("gemo.plugin.basedir", ".")).toAbsolutePath().getParent();
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        OWLDataFactory df = man.getOWLDataFactory();
        OWLOntology o = man.createOntology(IRI.create("urn:o"));
        OWLClass a = df.getOWLClass(IRI.create("urn:A"));
        OWLClass b = df.getOWLClass(IRI.create("urn:B"));
        OWLClass c = df.getOWLClass(IRI.create("urn:C"));
        org.semanticweb.owlapi.model.OWLAnnotationProperty note =
                df.getOWLAnnotationProperty(IRI.create("urn:note"));
        man.addAxiom(o, df.getOWLSubClassOfAxiom(a, b,
                Collections.singleton(df.getOWLAnnotation(note, df.getOWLLiteral("source-1")))));
        man.addAxiom(o, df.getOWLSubClassOfAxiom(a, b,
                Collections.singleton(df.getOWLAnnotation(note, df.getOWLLiteral("source-2")))));
        man.addAxiom(o, df.getOWLSubClassOfAxiom(b, c,
                Collections.singleton(df.getOWLAnnotation(df.getRDFSComment(), df.getOWLLiteral("c")))));
        GemoSettings s = new GemoSettings();
        s.python = python;
        s.gemoHome = home.toString();
        s.timeoutSeconds = 300;
        s.deductiveModule = true;
        GemoJob.GemoResult r = new GemoJob(s).run(o, Arrays.asList("urn:A", "urn:C"), Collections.emptyList(),
                dir, line -> { });
        assertTrue(r.ok(), r.status());
        OWLOntology dm = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(r.dm.toFile());
        assertFalse(dm.getLogicalAxioms().isEmpty());
        for (OWLAxiom ax : dm.getLogicalAxioms()) {
            assertTrue(o.containsAxiom(ax), "not in the ontology: " + ax);
        }
        java.util.Set<OWLAxiom> plain = new java.util.HashSet<>();
        for (OWLAxiom ax : dm.getLogicalAxioms()) {
            plain.add(ax.getAxiomWithoutAnnotations());
        }
        assertTrue(plain.contains(df.getOWLSubClassOfAxiom(a, b)) && plain.contains(df.getOWLSubClassOfAxiom(b, c)),
                plain.toString());
    }
}
