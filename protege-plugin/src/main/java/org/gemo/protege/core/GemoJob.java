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
        log.onLine("[plugin] exporting the active ontology to " + ont);
        exportOntology(ontology, ont);
        Files.write(sig, SignatureFile.render(concepts, roles).getBytes(StandardCharsets.UTF_8));
        return runFiles(ont, sig, out, log);
    }

    /** Runs GeMo on files that already exist (used by tests and by {@link #run}). */
    public GemoResult runFiles(Path ont, Path sig, Path out, ProcessRunner.LineListener log) throws Exception {
        List<String> cmd = GemoCommand.build(settings, ont, sig, out);
        log.onLine("[plugin] " + String.join(" ", cmd));
        Path cwd = settings.gemoHome == null || settings.gemoHome.trim().isEmpty() ? out
                : Path.of(settings.gemoHome.trim());
        runner = new ProcessRunner(cmd, cwd, GemoCommand.environment(settings, System.getenv()));
        long hard = settings.timeoutSeconds > 0 ? settings.timeoutSeconds + 120L : 0L;
        ProcessRunner.Result r = runner.run(log, hard);

        GemoResult res = new GemoResult();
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

        public String status() {
            if (cancelled) {
                return "cancelled";
            }
            if (killed) {
                return "killed";
            }
            Object s = summary == null ? null : summary.get("status");
            if (s != null) {
                return s.toString();
            }
            return exitCode == 0 ? "ok" : "error (exit code " + exitCode + ")";
        }

        public boolean ok() {
            return "ok".equals(status()) && gmStar != null;
        }
    }
}
