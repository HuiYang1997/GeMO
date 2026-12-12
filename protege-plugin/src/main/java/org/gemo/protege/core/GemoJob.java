package org.gemo.protege.core;

import java.io.IOException;
import java.io.OutputStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Collection;
import java.util.Comparator;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Stream;

import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.formats.FunctionalSyntaxDocumentFormat;
import org.semanticweb.owlapi.model.AxiomType;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyCreationException;
import org.semanticweb.owlapi.model.OWLOntologyManager;
import org.semanticweb.owlapi.model.OWLOntologyStorageException;

/**
 * One GeMo run: exports the ontology (imports closure, logical axioms and declarations) to OWL
 * functional syntax, writes the signature file, runs {@code python -m gemo} and collects the
 * result files.
 */
public final class GemoJob {

    private final GemoSettings settings;
    private volatile ProcessRunner runner;
    /** Set by {@link #cancel()}; also stops a run that has not started its process yet. */
    private final java.util.concurrent.atomic.AtomicBoolean cancelled =
            new java.util.concurrent.atomic.AtomicBoolean();

    public GemoJob(GemoSettings settings) {
        this.settings = settings.copy();
    }

    /** Export of the logical content of {@code ontology}'s imports closure. */
    public static void exportOntology(OWLOntology ontology, Path target)
            throws OWLOntologyCreationException, OWLOntologyStorageException, IOException {
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        OWLOntology copy = man.createOntology();
        Set<OWLAxiom> axioms = new HashSet<>();
        for (OWLOntology o : ontology.getImportsClosure()) {
            for (OWLAxiom ax : o.getLogicalAxioms()) {
                axioms.add(ax.getAxiomWithoutAnnotations());
            }
            axioms.addAll(o.getAxioms(AxiomType.DECLARATION));
        }
        man.addAxioms(copy, axioms);
        try (OutputStream out = Files.newOutputStream(target)) {
            man.saveOntology(copy, new FunctionalSyntaxDocumentFormat(), out);
        }
    }

    /**
     * Runs GeMo. {@code workDir} must exist; inputs and outputs are created inside it.
     */
    public GemoResult run(OWLOntology ontology, Collection<String> concepts, Collection<String> roles,
            Path workDir, ProcessRunner.LineListener log) throws Exception {
        settings.validate();
        Path ont = workDir.resolve("ontology.owl");
        Path sig = workDir.resolve("signature.txt");
        Path out = Files.createDirectories(workDir.resolve("out"));
        if (cancelled.get()) {
            return GemoResult.cancelledBeforeStart();
        }
        log.onLine("[plugin] exporting the active ontology to " + ont);
        exportOntology(ontology, ont);
        Files.write(sig, SignatureFile.render(concepts, roles).getBytes(StandardCharsets.UTF_8));
        return runFiles(ont, sig, out, log);
    }

    /** Runs GeMo on files that already exist (used by tests and by {@link #run}). */
    public GemoResult runFiles(Path ont, Path sig, Path out, ProcessRunner.LineListener log) throws Exception {
        if (cancelled.get()) {
            return GemoResult.cancelledBeforeStart();
        }
        // results of an earlier run in the same directory must never be shown as this run's
        for (String f : new String[] {GemoCommand.SUMMARY, GemoCommand.GM_STAR, GemoCommand.DM, GemoCommand.GM}) {
            Files.deleteIfExists(out.resolve(f));
        }
        List<String> cmd = GemoCommand.build(settings, ont, sig, out);
        log.onLine("[plugin] " + String.join(" ", cmd));
        Path cwd = settings.gemoHome == null || settings.gemoHome.trim().isEmpty() ? out
                : Path.of(settings.gemoHome.trim());
        // GeMo's temporary files go to a directory inside out, so that they are removed with
        // the job directory even if the process is killed
        Path tmp = Files.createDirectories(out.resolve("tmp"));
        Map<String, String> env = new java.util.HashMap<>(GemoCommand.environment(settings, System.getenv()));
        env.put("TMPDIR", tmp.toString());
        env.put("TEMP", tmp.toString());
        env.put("TMP", tmp.toString());
        ProcessRunner pr = new ProcessRunner(cmd, cwd, env);
        runner = pr;
        if (cancelled.get()) {  // cancel() may have run before the runner was published
            return GemoResult.cancelledBeforeStart();
        }
        long hard = settings.timeoutSeconds > 0 ? settings.timeoutSeconds + 120L : 0L;
        ProcessRunner.Result r = pr.run(log, hard);

        GemoResult res = new GemoResult();
        res.dmRequested = settings.deductiveModule;
        res.gmRequested = settings.generalModule;
        res.exitCode = r.exitCode;
        res.cancelled = r.cancelled;
        res.killed = r.timedOut;
        Path summary = out.resolve(GemoCommand.SUMMARY);
        if (Files.isRegularFile(summary)) {
            res.summary = FlatJson.parse(new String(Files.readAllBytes(summary), StandardCharsets.UTF_8));
        }
        res.gmStar = existing(out.resolve(GemoCommand.GM_STAR));
        res.dm = existing(out.resolve(GemoCommand.DM));
        res.gm = existing(out.resolve(GemoCommand.GM));
        return res;
    }

    public void cancel() {
        cancelled.set(true);
        ProcessRunner r = runner;
        if (r != null) {
            r.cancel();
        }
    }

    private static Path existing(Path p) {
        return Files.isRegularFile(p) ? p : null;
    }

    /** Recursively deletes a work directory (best effort). */
    public static void deleteQuietly(Path dir) {
        if (dir == null || !Files.exists(dir)) {
            return;
        }
        try (Stream<Path> walk = Files.walk(dir)) {
            walk.sorted(Comparator.reverseOrder()).forEach(p -> {
                try {
                    Files.deleteIfExists(p);
                } catch (IOException e) {
                    // ignore
                }
            });
        } catch (IOException e) {
            // ignore
        }
    }

    /** Outcome of a run. */
    public static final class GemoResult {
        public int exitCode;
        public boolean cancelled;
        public boolean killed;
        public Map<String, Object> summary;
        public Path gmStar;
        public Path dm;
        public Path gm;
        boolean dmRequested;
        boolean gmRequested;

        static GemoResult cancelledBeforeStart() {
            GemoResult r = new GemoResult();
            r.cancelled = true;
            r.exitCode = -1;
            return r;
        }

        public String status() {
            if (cancelled) {
                return "cancelled";
            }
            if (killed) {
                return "killed";
            }
            Object s = summary == null ? null : summary.get("status");
            if (s != null && (exitCode == 0 || !"ok".equals(s.toString()))) {
                return s.toString();
            }
            if (exitCode != 0) {
                return "error (exit code " + exitCode + ")";
            }
            return "error (no summary written)";
        }

        /** True only if GeMo exited normally, reported "ok" and wrote every requested file. */
        public boolean ok() {
            return exitCode == 0 && "ok".equals(status()) && gmStar != null
                    && (!dmRequested || dm != null) && (!gmRequested || gm != null);
        }
    }
}
