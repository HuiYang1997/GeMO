import java.io.File;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.*;
import java.util.concurrent.*;

import org.semanticweb.HermiT.ReasonerFactory;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.model.parameters.Imports;
import org.semanticweb.owlapi.reasoner.OWLReasoner;

import uk.ac.man.cs.lethe.forgetting.AlchTBoxForgetter;

/**
 * Semantic test oracle for GeMo.
 *
 * Usage: GeMoOracle ONTOLOGY RESULT SIGNATURE [--subset]
 *
 * Checks, with HermiT, that
 *   (1) soundness:      ONTOLOGY |= every logical axiom of RESULT;
 *   (2) completeness:   RESULT |= every axiom of a uniform interpolant of
 *                       ONTOLOGY for SIGNATURE computed by LETHE, i.e. RESULT
 *                       preserves all Sigma-entailments (Sigma-inseparability);
 *   (3) with --subset:  RESULT is a subset of ONTOLOGY (deductive module): every logical
 *                       axiom of RESULT, annotations included, is an axiom of the imports
 *                       closure of ONTOLOGY;
 *   (4) sampled:        RESULT |= every small Sigma-axiom C <= D of a sample that ONTOLOGY
 *                       entails.
 * RESULT stands for its imports closure. Prints one JSON object on the last line of stdout.
 */
public class GeMoOracle {
    static String esc(String s) {
        return s.replace("\\", "\\\\").replace("\"", "\\\"").replace("\n", " ");
    }

    public static void main(String[] args) throws Exception {
        String ontPath = args[0], resPath = args[1], sigPath = args[2];
        boolean subset = args.length > 3 && args[3].equals("--subset");

        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        OWLDataFactory df = man.getOWLDataFactory();
        OWLOntology ont = man.loadOntologyFromOntologyDocument(new File(ontPath));
        OWLOntologyManager man2 = OWLManager.createOWLOntologyManager();
        OWLOntology res = man2.loadOntologyFromOntologyDocument(new File(resPath));

        // signature file, read exactly as GeMo's load_signature does: every line, UTF-8 with an
        // optional BOM, names separated by ASCII space/tab/FF/VT, optionally written <IRI>;
        // line 1 holds concept names only (classes of the imports closure of the ontology;
        // owl:Thing and owl:Nothing are accepted and change nothing), line 2 role names only
        // (its object properties), and a name on a further line is a concept if the ontology has
        // such a class, else a role if it has such a role; any other name is ignored
        String sigText = new String(Files.readAllBytes(Paths.get(sigPath)), java.nio.charset.StandardCharsets.UTF_8);
        if (sigText.startsWith("\uFEFF")) sigText = sigText.substring(1);
        String[] lines = sigText.split("\r\n|\n|\r", -1);
        Set<String> sigConcepts = new HashSet<>(), sigRoles = new HashSet<>();
        for (int i = 0; i < lines.length; i++)
            for (String t : lines[i].split("[ \t\f\u000B]+")) {
                if (t.isEmpty()) continue;
                if (t.startsWith("<") && t.endsWith(">")) t = t.substring(1, t.length() - 1);
                IRI iri = IRI.create(t);
                boolean isC = ont.containsClassInSignature(iri, Imports.INCLUDED);
                boolean isR = ont.containsObjectPropertyInSignature(iri, Imports.INCLUDED);
                if (iri.isThing() || iri.isNothing()) continue;
                if (i == 0) { if (isC) sigConcepts.add(t); }
                else if (i == 1) { if (isR) sigRoles.add(t); }
                else if (isC) sigConcepts.add(t);
                else if (isR) sigRoles.add(t);
            }
        Set<String> sigNames = new HashSet<>(sigConcepts);
        sigNames.addAll(sigRoles);

        Set<OWLEntity> toForget = new HashSet<>();
        for (OWLClass c : ont.getClassesInSignature(Imports.INCLUDED))
            if (!c.isOWLThing() && !c.isOWLNothing() && !sigConcepts.contains(c.getIRI().toString()))
                toForget.add(c);
        for (OWLObjectProperty p : ont.getObjectPropertiesInSignature(Imports.INCLUDED))
            if (!sigRoles.contains(p.getIRI().toString())) toForget.add(p);

        List<String> problems = new ArrayList<>();

        // the result is its imports closure (GeMo writes none, but a result may import axioms)
        Set<OWLLogicalAxiom> resAxioms = res.getLogicalAxioms(Imports.INCLUDED);

        // (3) subset: every logical axiom of RESULT is an axiom of the imports closure of
        //     ONTOLOGY, exactly, i.e. including its annotations (OWLAxiom.equals compares
        //     annotations). not_in_O_ignoring_annotations counts the axioms that are not even
        //     an axiom of ONTOLOGY with its annotations removed.
        int notInO = 0, notInOIgnoringAnnotations = 0;
        if (subset) {
            Set<OWLAxiom> oAx = new HashSet<>(ont.getLogicalAxioms(Imports.INCLUDED));
            Set<OWLAxiom> oAxPlain = new HashSet<>();
            for (OWLAxiom a : oAx) oAxPlain.add(a.getAxiomWithoutAnnotations());
            for (OWLAxiom ax : resAxioms)
                if (!oAx.contains(ax)) {
                    notInO++;
                    boolean plain = oAxPlain.contains(ax.getAxiomWithoutAnnotations());
                    if (!plain) notInOIgnoringAnnotations++;
                    if (problems.size() < 10)
                        problems.add((plain ? "NOT_IN_O (annotations differ): " : "NOT_IN_O: ") + ax);
                }
        }

        // inconsistent inputs: HermiT answers no entailment query for them. If O is inconsistent,
        // soundness is trivial and the result must be inconsistent too (O entails the
        // Sigma-axiom owl:Thing SubClassOf owl:Nothing); a consistent O with an inconsistent
        // result is unsound.
        OWLReasoner rO = new ReasonerFactory().createReasoner(ont);
        boolean resConsistent = new ReasonerFactory().createReasoner(res).isConsistent();
        if (!rO.isConsistent()) {
            int lost = resConsistent ? 1 : 0;
            if (lost > 0) problems.add("SAMPLED_SIGMA_ENTAILMENT_LOST: SubClassOf(owl:Thing owl:Nothing) (O is inconsistent)");
            emit(0, 0, lost, 1, notInO, notInOIgnoringAnnotations, "inconsistent_O", -1, resAxioms.size(), problems);
            return;
        }

        // (1) soundness
        int unsound = 0;
        for (OWLAxiom ax : resAxioms) {
            if (!rO.isEntailed(ax)) {
                unsound++;
                if (problems.size() < 10) problems.add("NOT_ENTAILED_BY_O: " + ax);
            }
        }
        if (!resConsistent) {  // an inconsistent result entails everything: nothing can be lost
            emit(unsound, 0, 0, 0, notInO, notInOIgnoringAnnotations, "inconsistent_result", -1, resAxioms.size(), problems);
            return;
        }

        // (4) independent sampled check: small Sigma-axioms C <= D over Sigma-concepts; every one
        //     entailed by ONTOLOGY must be entailed by RESULT. The candidate expressions are
        //     generated lazily from their index (the full pool has ~8*m*n^2 elements for n
        //     concept and m role names), in two rounds:
        //     (a) the first SAMPLE_BUDGET pairs in the fixed order lhs x pool below (all pairs if
        //         there are fewer), as in earlier versions of this oracle;
        //     (b) up to SAMPLE_BUDGET further pairs, stratified over the kinds of C and D
        //         (literal, Er.F, Ar.F, Er.(L1 and L2), Ar.(L1 or L2), A1 and A2), drawn by a
        //         seeded generator, so that every kind of left-hand side is sampled also when the
        //         pool exceeds the budget.
        int sampledMissing = 0, sampledChecked = 0;
        {
            List<OWLClassExpression> atoms = new ArrayList<>();
            List<OWLObjectProperty> roles = new ArrayList<>();
            for (String n : sigConcepts) atoms.add(df.getOWLClass(IRI.create(n)));
            for (String n : sigRoles) roles.add(df.getOWLObjectProperty(IRI.create(n)));
            List<OWLClassExpression> lits = new ArrayList<>();
            for (OWLClassExpression a : atoms) { lits.add(a); lits.add(df.getOWLObjectComplementOf(a)); }
            List<OWLClassExpression> fillers = new ArrayList<>(lits);
            fillers.add(df.getOWLThing());
            fillers.add(df.getOWLNothing());
            Samples sm = new Samples(df, atoms, roles, lits, fillers);
            OWLReasoner rM2 = new ReasonerFactory().createReasoner(res);
            Set<OWLAxiom> checked = new HashSet<>();
            List<OWLAxiom> toCheck = new ArrayList<>();

            // (a) pool = lits, owl:Thing, owl:Nothing, then per role r and filler F in
            //     lits + {owl:Thing, owl:Nothing}: Er.F, Ar.F, and, if F is a literal, for every
            //     other literal G: Er.(F and G), Ar.(F or G); lhs = pool, then Ai and Aj (i < j)
            Seq pool = sm.pool(), lhs = Samples.concat(pool, sm.conj());
            long budget = SAMPLE_BUDGET;
            outer:
            for (long i = 0; i < lhs.size(); i++) {
                OWLClassExpression c = lhs.get(i);
                if (c.isOWLNothing()) continue;
                for (long j = 0; j < pool.size(); j++) {
                    OWLClassExpression d = pool.get(j);
                    if (c.equals(d) || d.isOWLThing()) continue;
                    if (budget-- <= 0) break outer;
                    OWLAxiom ax = df.getOWLSubClassOfAxiom(c, d);
                    if (checked.add(ax)) toCheck.add(ax);
                }
            }

            // (b) strata: kind of C x kind of D; the budget is shared out evenly, smallest strata
            //     first, a stratum's unused share passing on to the larger ones
            Seq[] lhsKinds = {sm.litsWith(df.getOWLThing()), sm.restr(true), sm.restr(false),
                              sm.pairRestr(true), sm.pairRestr(false), sm.conj()};
            Seq[] rhsKinds = {sm.litsWith(df.getOWLNothing()), sm.restr(true), sm.restr(false),
                              sm.pairRestr(true), sm.pairRestr(false)};
            List<Seq[]> strata = new ArrayList<>();
            for (Seq x : lhsKinds)
                for (Seq y : rhsKinds)
                    if (x.size() > 0 && y.size() > 0) strata.add(new Seq[]{x, y});
            strata.sort(Comparator.comparingDouble(st -> (double) st[0].size() * st[1].size()));
            long extra = SAMPLE_BUDGET;
            Random rnd = new Random(20230819L);
            for (int k = 0; k < strata.size(); k++) {
                Seq x = strata.get(k)[0], y = strata.get(k)[1];
                long quota = extra / (strata.size() - k), taken = 0;
                double size = (double) x.size() * y.size();
                if (size <= 4.0 * quota) {  // small stratum: all of its pairs, in index order
                    for (long i = 0; i < x.size() && taken < quota; i++)
                        for (long j = 0; j < y.size() && taken < quota; j++)
                            if (addSample(df, x.get(i), y.get(j), checked, toCheck)) taken++;
                } else {  // large stratum: seeded random pairs
                    for (long attempt = 0; attempt < 8 * quota && taken < quota; attempt++)
                        if (addSample(df, x.get(Math.floorMod(rnd.nextLong(), x.size())),
                                      y.get(Math.floorMod(rnd.nextLong(), y.size())), checked, toCheck))
                            taken++;
                }
                extra -= taken;
            }

            for (OWLAxiom ax : toCheck) {
                sampledChecked++;
                if (rO.isEntailed(ax) && !rM2.isEntailed(ax)) {
                    sampledMissing++;
                    if (problems.size() < 10) problems.add("SAMPLED_SIGMA_ENTAILMENT_LOST: " + ax);
                }
            }
        }

        // (2) completeness w.r.t. LETHE's uniform interpolant (after (4): LETHE does not always
        //     terminate, so it gets UI_TIMEOUT_SECONDS in a daemon thread that emit() ends)
        String uiStatus = "ok";
        int missing = 0, uiSize = -1;
        try {
            ExecutorService lethe = Executors.newSingleThreadExecutor(r -> {
                Thread t = new Thread(r, "lethe");
                t.setDaemon(true);
                return t;
            });
            Future<OWLOntology> forgetting = lethe.submit(() -> new AlchTBoxForgetter().forget(ont, toForget));
            OWLOntology ui = forgetting.get(UI_TIMEOUT_SECONDS, TimeUnit.SECONDS);
            uiSize = ui.getLogicalAxiomCount();
            Set<OWLEntity> uiSig = new HashSet<>(ui.getSignature());
            boolean fresh = false;
            for (OWLEntity e : uiSig) {
                if (e.isOWLClass() && (e.asOWLClass().isOWLThing() || e.asOWLClass().isOWLNothing())) continue;
                if (e.isBuiltIn()) continue;
                if (!sigNames.contains(e.getIRI().toString())) { fresh = true; break; }
            }
            if (fresh) {
                uiStatus = "ui_has_fresh_names";
            } else {
                OWLReasoner rM = new ReasonerFactory().createReasoner(res);
                for (OWLAxiom ax : ui.getLogicalAxioms()) {
                    if (!rM.isEntailed(ax)) {
                        missing++;
                        if (problems.size() < 10) problems.add("SIGMA_ENTAILMENT_LOST: " + ax);
                    }
                }
            }
        } catch (TimeoutException t) {
            uiStatus = "ui_timeout";
        } catch (ExecutionException t) {
            uiStatus = "ui_error:" + t.getCause().getClass().getSimpleName();
        } catch (Throwable t) {
            uiStatus = "ui_error:" + t.getClass().getSimpleName();
        }

        emit(unsound, missing, sampledMissing, sampledChecked, notInO, notInOIgnoringAnnotations, uiStatus, uiSize,
             resAxioms.size(), problems);
    }

    static final long SAMPLE_BUDGET = 4000;
    static final long UI_TIMEOUT_SECONDS = 120;

    static boolean addSample(OWLDataFactory df, OWLClassExpression c, OWLClassExpression d,
                             Set<OWLAxiom> checked, List<OWLAxiom> toCheck) {
        if (c.equals(d) || c.isOWLNothing() || d.isOWLThing()) return false;
        OWLAxiom ax = df.getOWLSubClassOfAxiom(c, d);
        if (!checked.add(ax)) return false;
        toCheck.add(ax);
        return true;
    }

    /** A list of class expressions whose elements are built on demand from their index. */
    interface Seq {
        long size();
        OWLClassExpression get(long i);
    }

    /** The candidate expressions of the sampled check, indexed without being materialised. */
    static class Samples {
        final OWLDataFactory df;
        final List<OWLClassExpression> atoms, lits, fillers;
        final List<OWLObjectProperty> roles;
        final long n, m, l, f;  // #atoms, #roles, #literals (2n), #fillers (2n+2)

        Samples(OWLDataFactory df, List<OWLClassExpression> atoms, List<OWLObjectProperty> roles,
                List<OWLClassExpression> lits, List<OWLClassExpression> fillers) {
            this.df = df; this.atoms = atoms; this.roles = roles; this.lits = lits; this.fillers = fillers;
            n = atoms.size(); m = roles.size(); l = lits.size(); f = fillers.size();
        }

        static Seq of(long size, java.util.function.LongFunction<OWLClassExpression> get) {
            return new Seq() {
                public long size() { return size; }
                public OWLClassExpression get(long i) { return get.apply(i); }
            };
        }

        static Seq concat(Seq a, Seq b) {
            return of(a.size() + b.size(), i -> i < a.size() ? a.get(i) : b.get(i - a.size()));
        }

        /** The k-th pair (a, b), a < b < size, in lexicographic order. */
        static long[] pair(long k, long size) {
            long lo = 0, hi = size - 2;  // largest a with start(a) <= k, start(a) = a*size - a(a+1)/2
            while (lo < hi) {
                long mid = (lo + hi + 1) / 2;
                if (mid * size - mid * (mid + 1) / 2 <= k) lo = mid; else hi = mid - 1;
            }
            return new long[]{lo, lo + 1 + k - (lo * size - lo * (lo + 1) / 2)};
        }

        static long pairs(long size) { return size * (size - 1) / 2; }

        OWLClassExpression lit(long i) { return lits.get((int) i); }

        OWLClassExpression restr(boolean some, OWLObjectProperty r, OWLClassExpression x) {
            return some ? df.getOWLObjectSomeValuesFrom(r, x) : df.getOWLObjectAllValuesFrom(r, x);
        }

        /** Er.(L1 and L2) or Ar.(L1 or L2). */
        OWLClassExpression pairRestr(boolean some, OWLObjectProperty r, long a, long b) {
            return some ? df.getOWLObjectSomeValuesFrom(r, df.getOWLObjectIntersectionOf(lit(a), lit(b)))
                        : df.getOWLObjectAllValuesFrom(r, df.getOWLObjectUnionOf(lit(a), lit(b)));
        }

        Seq litsWith(OWLClassExpression extra) {
            return of(l + 1, i -> i < l ? lit(i) : extra);
        }

        Seq restr(boolean some) {
            return of(m * f, i -> restr(some, roles.get((int) (i / f)), fillers.get((int) (i % f))));
        }

        Seq pairRestr(boolean some) {
            long p = pairs(l);
            return of(m * p, i -> {
                long[] ab = pair(i % p, l);
                return pairRestr(some, roles.get((int) (i / p)), ab[0], ab[1]);
            });
        }

        Seq conj() {
            return of(pairs(n), i -> {
                long[] ab = pair(i, n);
                return df.getOWLObjectIntersectionOf(atoms.get((int) ab[0]), atoms.get((int) ab[1]));
            });
        }

        /** The pool of round (a): lits, owl:Thing, owl:Nothing, then one block per role r: for
         *  every filler F, Er.F, Ar.F and, if F is a literal, for every other literal G (in
         *  order) Er.(F and G), Ar.(F or G). */
        Seq pool() {
            long head = l + 2, litPart = l * 2 * l, block = litPart + 2 * (f - l);
            return of(head + m * block, i -> {
                if (i < l) return lit(i);
                if (i == l) return df.getOWLThing();
                if (i == l + 1) return df.getOWLNothing();
                long j = i - head, w = j % block;
                OWLObjectProperty r = roles.get((int) (j / block));
                if (w >= litPart) {
                    long fi = l + (w - litPart) / 2;
                    return restr((w - litPart) % 2 == 0, r, fillers.get((int) fi));
                }
                long fi = w / (2 * l), x = w % (2 * l);
                if (x < 2) return restr(x == 0, r, fillers.get((int) fi));
                long t = (x - 2) / 2, gi = t < fi ? t : t + 1;
                return x % 2 == 0 ? df.getOWLObjectSomeValuesFrom(r, df.getOWLObjectIntersectionOf(lit(fi), lit(gi)))
                                  : df.getOWLObjectAllValuesFrom(r, df.getOWLObjectUnionOf(lit(fi), lit(gi)));
            });
        }
    }

    static void emit(int unsound, int missing, int sampledMissing, int sampledChecked, int notInO, int notInOPlain,
                     String uiStatus, int uiSize, int resultSize, List<String> problems) {
        StringBuilder sb = new StringBuilder();
        sb.append("{\"unsound\":").append(unsound)
          .append(",\"missing\":").append(missing)
          .append(",\"sampled_missing\":").append(sampledMissing)
          .append(",\"sampled_checked\":").append(sampledChecked)
          .append(",\"not_in_O\":").append(notInO)
          .append(",\"not_in_O_ignoring_annotations\":").append(notInOPlain)
          .append(",\"ui_status\":\"").append(uiStatus).append("\"")
          .append(",\"ui_size\":").append(uiSize)
          .append(",\"result_size\":").append(resultSize)
          .append(",\"problems\":[");
        for (int i = 0; i < problems.size(); i++) {
            if (i > 0) sb.append(",");
            sb.append("\"").append(esc(problems.get(i))).append("\"");
        }
        sb.append("]}");
        System.out.println(sb);
        System.exit(0);
    }
}
