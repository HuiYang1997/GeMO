package org.gemo.protege.core;

import java.io.IOException;
import java.io.Writer;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.Callable;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.stream.Stream;

import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.AxiomType;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyCreationException;

/**
 * One GeMo run: exports the ontology (imports closure, logical axioms exactly as they are, with
 * their annotations, and declarations) to OWL functional syntax, writes the signature file, runs
 * {@code python -m gemo} and collects the result files.
 *
 * <p>A job runs at most once. It ends exactly once, completed (with a result), failed (with an
 * exception) or cancelled: {@link #cancel()} is accepted only while the job has not ended, and
 * once accepted the job returns a cancelled result (never results, never an exception), however
 * far the run had progressed.
 */
public final class GemoJob {

    private static final int ACTIVE = 0;
    private static final int CANCELLED = 1;
    private static final int COMPLETED = 2;
    private static final int FAILED = 3;

    private final GemoSettings settings;
    private volatile ProcessRunner runner;
    /**
     * ACTIVE until the single transition to CANCELLED ({@link #cancel()}), COMPLETED (a result) or
     * FAILED (an exception) ({@link #terminate}).
     */
    private final AtomicInteger state = new AtomicInteger(ACTIVE);
    private final AtomicBoolean started = new AtomicBoolean();

    public GemoJob(GemoSettings settings) {
        this.settings = settings.copy();
    }

    /**
     * The logical content of {@code ontology}'s imports closure: its logical axioms unchanged
     * (annotations included, so that the deductive module can consist of the axioms exactly as
     * they occur in the ontology) and its declarations. The list is a copy (OWL API axioms are
     * immutable): take it on the thread that edits the ontology (Protégé's event dispatch thread),
     * so that it is one version of the ontology, and export it in the background.
     */
    public static List<OWLAxiom> snapshot(OWLOntology ontology) {
        Set<OWLAxiom> axioms = new HashSet<>();
        for (OWLOntology o : ontology.getImportsClosure()) {
            axioms.addAll(o.getLogicalAxioms());
            axioms.addAll(o.getAxioms(AxiomType.DECLARATION));
        }
        return Collections.unmodifiableList(new ArrayList<>(axioms));
    }

    /** Exports {@link #snapshot} of {@code ontology} ({@link #exportAxioms}). */
    public static void exportOntology(OWLOntology ontology, Path target) throws IOException {
        exportAxioms(snapshot(ontology), target);
    }

    /**
     * Writes the axioms as an anonymous ontology in OWL functional syntax that parses back to
     * exactly these axioms ({@link RoundTripRenderer}): one axiom per line, IRIs written in full,
     * and none of the comments that {@code saveOntology} adds ("# Class: IRI", which an IRI with a
     * line break turns into OWL text).
     */
    public static void exportAxioms(Collection<? extends OWLAxiom> axioms, Path target) throws IOException {
        List<OWLAxiom> sorted = new ArrayList<>(axioms);
        Collections.sort(sorted);
        OWLOntology empty;
        try {
            empty = OWLManager.createOWLOntologyManager().createOntology();
        } catch (OWLOntologyCreationException e) {
            throw new IOException(e);
        }
        try (Writer w = Files.newBufferedWriter(target, StandardCharsets.UTF_8)) {
            w.write("Ontology(\n");
            RoundTripRenderer renderer = new RoundTripRenderer(empty, w);
            for (OWLAxiom ax : sorted) {
                ax.accept(renderer);
                w.write("\n");
            }
            w.write(")\n");
        }
    }

    /**
     * Runs GeMo on the ontology as it is now ({@link #snapshot}); the caller must make sure that
     * it does not change meanwhile. {@code workDir} must exist; the job creates its inputs and
     * outputs in a new private directory inside it.
     */
    public GemoResult run(OWLOntology ontology, Collection<String> concepts, Collection<String> roles,
            Path workDir, ProcessRunner.LineListener log) throws Exception {
        start();
        // the snapshot is taken inside the job, so that its failure ends the job (as FAILED, or
        // cancelled if a cancellation was accepted before)
        return terminate(() -> state.get() == CANCELLED ? GemoResult.cancelledBeforeStart()
                : exportAndExecute(snapshot(ontology), concepts, roles, workDir, log));
    }

    /**
     * Runs GeMo on the ontology that consists of {@code axioms} (e.g. a {@link #snapshot}).
     * {@code workDir} must exist; the job creates its inputs and outputs in a new private
     * directory inside it.
     */
    public GemoResult run(Collection<? extends OWLAxiom> axioms, Collection<String> concepts,
            Collection<String> roles, Path workDir, ProcessRunner.LineListener log) throws Exception {
        start();
        return terminate(() -> exportAndExecute(axioms, concepts, roles, workDir, log));
    }

    private GemoResult exportAndExecute(Collection<? extends OWLAxiom> axioms, Collection<String> concepts,
            Collection<String> roles, Path workDir, ProcessRunner.LineListener log) throws Exception {
        settings.validate();
        Path dir = Files.createTempDirectory(workDir.toRealPath(), "gemo-job-");
        Path ont = dir.resolve("ontology.owl");
        Path sig = dir.resolve("signature.txt");
        Path out = Files.createDirectories(dir.resolve("out"));
        if (state.get() == CANCELLED) {
            return GemoResult.cancelledBeforeStart();
        }
        log.onLine("[plugin] exporting the active ontology to " + ont);
        exportAxioms(axioms, ont);
        Files.write(sig, SignatureFile.render(concepts, roles).getBytes(StandardCharsets.UTF_8));
        return execute(ont, sig, out, log);
    }

    /**
     * Runs GeMo on files that already exist (used by tests and by {@link #run}). The results are
     * written to a new private directory inside {@code outDir} ({@link GemoResult#outputDir}); no
     * file that the job did not create is deleted or overwritten, so concurrent jobs may share
     * {@code outDir}. Relative paths are resolved against the current directory of this JVM, and
     * through symbolic links as the file system does.
     */
    public GemoResult runFiles(Path ont, Path sig, Path outDir, ProcessRunner.LineListener log) throws Exception {
        start();
        return terminate(() -> execute(ont, sig, outDir, log));
    }

    private void start() {
        if (!started.compareAndSet(false, true)) {
            throw new IllegalStateException("A GemoJob runs only once.");
        }
    }

    /**
     * Runs {@code body}, which returns either a cancelled result (the job is CANCELLED) or a
     * result it has made final by the transition ACTIVE to COMPLETED. An exception ends the job
     * as FAILED and is thrown, unless a cancellation was accepted before: then the result is the
     * cancelled result that cancellation promised.
     */
    private GemoResult terminate(Callable<GemoResult> body) throws Exception {
        try {
            return body.call();
        } catch (Throwable t) {
            if (state.compareAndSet(ACTIVE, FAILED) || state.get() != CANCELLED) {
                throw t;
            }
            return GemoResult.cancelledBeforeStart();
        }
    }

    private GemoResult execute(Path ont, Path sig, Path outDir, ProcessRunner.LineListener log) throws Exception {
        settings.validate();
        if (state.get() == CANCELLED) {
            return GemoResult.cancelledBeforeStart();
        }
        // every path is absolute, the real path of the file (the child process runs in another
        // working directory; lexical normalisation of "link/.." would name another file)
        Path ontology = ont.toRealPath();
        Path signature = sig.toRealPath();
        Path out = Files.createTempDirectory(Files.createDirectories(outDir).toRealPath(), "gemo-run-");
        List<String> cmd = GemoCommand.build(settings, ontology, signature, out);
        log.onLine("[plugin] " + String.join(" ", cmd));
        Path cwd = settings.gemoHome == null || settings.gemoHome.trim().isEmpty() ? out
                : GemoCommand.absolute(Path.of(settings.gemoHome.trim()));
        // GeMo's temporary files go to a directory of this run, removed when the run ends
        Path tmp = Files.createDirectories(out.resolve("tmp"));
        Map<String, String> env = new java.util.HashMap<>(GemoCommand.environment(settings, System.getenv()));
        env.put("TMPDIR", tmp.toString());
        env.put("TEMP", tmp.toString());
        env.put("TMP", tmp.toString());
        ProcessRunner pr = new ProcessRunner(cmd, cwd, env);
        runner = pr;
        try {
            if (state.get() == CANCELLED) {  // cancel() may have run before the runner was published
                return GemoResult.cancelledBeforeStart();
            }
            long hard = settings.timeoutSeconds > 0 ? settings.timeoutSeconds + 120L : 0L;
            ProcessRunner.Result r = pr.run(log, hard);
            if (r.cancelled || state.get() == CANCELLED) {
                return cancelled(r.exitCode);
            }
            log.onLine("[plugin] GeMo exited with code " + r.exitCode + "; collecting the results");

            GemoResult res = new GemoResult();
            res.dmRequested = settings.deductiveModule;
            res.gmRequested = settings.generalModule;
            res.exitCode = r.exitCode;
            res.killed = r.timedOut;
            res.outputDir = out;
            Path summary = out.resolve(GemoCommand.SUMMARY);
            // the summary of a killed process may be incomplete: it is not read
            if (!r.timedOut && Files.isRegularFile(summary)) {
                try {
                    res.summary = FlatJson.parse(new String(Files.readAllBytes(summary), StandardCharsets.UTF_8));
                } catch (RuntimeException e) {
                    res.summaryUnreadable = true;
                    log.onLine("[plugin] could not read " + summary + ": " + e.getMessage());
                }
            }
            res.gmStar = existing(out.resolve(GemoCommand.GM_STAR));
            res.dm = existing(out.resolve(GemoCommand.DM));
            res.gm = existing(out.resolve(GemoCommand.GM));
            // the single transition that decides between a result and a cancellation
            if (!state.compareAndSet(ACTIVE, COMPLETED)) {
                return cancelled(r.exitCode);
            }
            return res;
        } finally {
            deleteQuietly(tmp);
        }
    }

    private static GemoResult cancelled(int exitCode) {
        GemoResult r = new GemoResult();
        r.cancelled = true;
        r.exitCode = exitCode;
        return r;
    }

    /**
     * Cancels the job, unless it has already ended. Returns true if the cancellation was accepted:
     * then the job returns a cancelled result. Returns false if the job had already completed
     * (its result stands) or failed (its exception stands).
     */
    public boolean cancel() {
        if (!state.compareAndSet(ACTIVE, CANCELLED)) {
            return state.get() == CANCELLED;
        }
        ProcessRunner r = runner;
        if (r != null) {
            r.cancel();
        }
        return true;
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
        /** The private directory of this run that holds the result files (null if none). */
        public Path outputDir;
        /** A summary file was written but could not be parsed. */
        public boolean summaryUnreadable;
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
            return summaryUnreadable ? "error (unreadable summary)" : "error (no summary written)";
        }

        /** True only if GeMo exited normally, reported "ok" and wrote every requested file. */
        public boolean ok() {
            return exitCode == 0 && "ok".equals(status()) && gmStar != null
                    && (!dmRequested || dm != null) && (!gmRequested || gm != null);
        }
    }
}
