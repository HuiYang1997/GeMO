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
import org.semanticweb.owlapi.util.OWLObjectDuplicator;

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
 *                       closure of ONTOLOGY (not_in_O), and so is every axiom of RESULT of any
 *                       kind, declarations and annotation axioms included (not_in_O_all_axioms).
 *                       The two documents are parsed separately, and the OWL API gives the
 *                       anonymous individuals (blank nodes, _:x) of each parse fresh ids, so
 *                       axioms are compared modulo one injective renaming of the anonymous
 *                       individuals of RESULT into those of ONTOLOGY, the same for all axioms
 *                       compared: a RESULT that splits one shared blank node of ONTOLOGY in two,
 *                       or merges two, is not a subset;
 *   (4) sampled:        RESULT |= every small Sigma-axiom C <= D of a sample that ONTOLOGY
 *                       entails;
 *   (5) Sigma-axioms:   RESULT |= every ALC concept axiom (SubClassOf, EquivalentClasses,
 *                       DisjointClasses) of the imports closure of ONTOLOGY whose names are all
 *                       in the typed signature (sigma_axioms_missing, of sigma_axioms_checked).
 * A Sigma-axiom of LETHE's interpolant that RESULT does not entail (missing, unreliable: LETHE
 * may be wrong) is checked against ONTOLOGY: an ALC concept axiom that ONTOLOGY entails is a
 * confirmed loss (missing_confirmed); one whose check fails is missing_unresolved.
 * RESULT stands for its imports closure. Prints one JSON object on the last line of stdout.
 */
public class GeMoOracle {
    /** A JSON string literal body: printable ASCII as is, everything else (control characters,
     *  U+2028/U+2029, any non-ASCII character, lone surrogates) as a \\uXXXX escape, so that
     *  the output line is pure ASCII and contains no line terminator of any kind. */
    static String esc(String s) {
        StringBuilder b = new StringBuilder(s.length() + 16);
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            if (c == '"' || c == '\\') b.append('\\').append(c);
            else if (c >= 0x20 && c < 0x7F) b.append(c);
            else b.append(String.format("\\u%04x", (int) c));
        }
        return b.toString();
    }

    public static void main(String[] args) throws Exception {
        try {
            run(args);
        } catch (StackOverflowError e) {
            System.err.println("Ontology nested too deeply for the bundled OWL API or reasoner");
            System.exit(1);
        }
    }

    static void run(String[] args) throws Exception {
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
        //     annotations); not_in_O_ignoring_annotations counts the logical axioms that are not
        //     even an axiom of ONTOLOGY with its annotations removed, not_in_O_all_axioms the
        //     axioms of any kind (declarations, annotation assertions, ...) that are not axioms
        //     of ONTOLOGY. Each count is taken modulo the best injective renaming of anonymous
        //     individuals (see AnonMatcher); subset_search_incomplete says that the search for
        //     it was cut short, the counts being upper bounds then.
        int notInO = 0, notInOIgnoringAnnotations = 0, notInOAll = 0;
        boolean subsetIncomplete = false;
        if (subset) {
            // (the time stamps that the OWL API puts in annotations of axioms it generates while
            // parsing, e.g. for DisjointClasses(A A), are normalised: the two parses can differ)
            Normaliser nz = new Normaliser(man, ont.getAxioms(Imports.INCLUDED), res.getAxioms(Imports.INCLUDED));
            List<OWLAxiom> oAll = nz.all(ont.getAxioms(Imports.INCLUDED));
            List<OWLAxiom> oLogical = nz.all(ont.getLogicalAxioms(Imports.INCLUDED));
            Set<OWLAxiom> oPlain = new LinkedHashSet<>();
            for (OWLAxiom a : oLogical) oPlain.add(a.getAxiomWithoutAnnotations());
            List<OWLAxiom> resLogical = nz.all(resAxioms);
            List<OWLAxiom> resPlain = new ArrayList<>();
            for (OWLAxiom a : resLogical) resPlain.add(a.getAxiomWithoutAnnotations());

            AnonMatcher logical = new AnonMatcher(man, resLogical, oLogical, true);
            AnonMatcher plain = new AnonMatcher(man, resPlain, new ArrayList<>(oPlain), false);
            AnonMatcher all = new AnonMatcher(man, nz.all(res.getAxioms(Imports.INCLUDED)), oAll, true);
            notInO = logical.unmatched.size();
            notInOIgnoringAnnotations = plain.unmatched.size();
            notInOAll = all.unmatched.size();
            subsetIncomplete = logical.incomplete || plain.incomplete || all.incomplete;
            Set<OWLAxiom> plainMissing = new HashSet<>(plain.unmatched);
            for (OWLAxiom ax : logical.unmatched)
                if (problems.size() < 10)
                    problems.add((plainMissing.contains(ax.getAxiomWithoutAnnotations())
                                  ? "NOT_IN_O: " : "NOT_IN_O (annotations or blank nodes differ): ") + ax);
            for (OWLAxiom ax : all.unmatched)
                if (!ax.isLogicalAxiom() && problems.size() < 10) problems.add("NOT_IN_O (non-logical axiom): " + ax);
        }
        final int fNotInO = notInO, fNotInOPlain = notInOIgnoringAnnotations, fNotInOAll = notInOAll;
        final boolean fSubsetIncomplete = subsetIncomplete;
        subsetFields = sb -> sb.append(",\"not_in_O\":").append(fNotInO)
                               .append(",\"not_in_O_ignoring_annotations\":").append(fNotInOPlain)
                               .append(",\"not_in_O_all_axioms\":").append(fNotInOAll)
                               .append(",\"subset_search_incomplete\":").append(fSubsetIncomplete);

        // inconsistent inputs: HermiT answers no entailment query for them. If O is inconsistent,
        // soundness is trivial and the result must be inconsistent too (O entails the
        // Sigma-axiom owl:Thing SubClassOf owl:Nothing); a consistent O with an inconsistent
        // result is unsound.
        OWLReasoner rO = new ReasonerFactory().createReasoner(ont);
        boolean resConsistent = new ReasonerFactory().createReasoner(res).isConsistent();
        if (!rO.isConsistent()) {
            int lost = resConsistent ? 1 : 0;
            if (lost > 0) problems.add("SAMPLED_SIGMA_ENTAILMENT_LOST: SubClassOf(owl:Thing owl:Nothing) (O is inconsistent)");
            emit(0, 0, lost, 1, "inconsistent_O", -1, resAxioms.size(), problems);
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
            emit(unsound, 0, 0, 0, "inconsistent_result", -1, resAxioms.size(), problems);
            return;
        }

        // (5) every ALC Sigma-axiom of ONTOLOGY itself (imports included) must be entailed by
        //     RESULT: the sample (4) holds only axioms with few names, and cannot see the loss
        //     of e.g. A and B and C SubClassOf D (audit round 8)
        {
            OWLReasoner rM5 = new ReasonerFactory().createReasoner(res);
            Set<OWLAxiom> seen = new HashSet<>();
            for (OWLLogicalAxiom ax0 : ont.getLogicalAxioms(Imports.INCLUDED)) {
                OWLAxiom ax = ax0.getAxiomWithoutAnnotations();
                if (!seen.add(ax) || !alcSigmaAxiom(ax, sigConcepts, sigRoles)) continue;
                sigmaAxiomsChecked++;
                if (!rM5.isEntailed(ax)) {
                    sigmaAxiomsMissing++;
                    if (problems.size() < 10) problems.add("SIGMA_AXIOM_OF_O_LOST: " + ax);
                }
            }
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
                        // LETHE's evidence, checked: a loss if ONTOLOGY entails this ALC Sigma-axiom
                        OWLAxiom plain = ax.getAxiomWithoutAnnotations();
                        if (!alcSigmaAxiom(plain, sigConcepts, sigRoles)) continue;
                        try {
                            if (rO.isEntailed(plain)) {
                                missingConfirmed++;
                                if (problems.size() < 10) problems.add("SIGMA_ENTAILMENT_LOST_CONFIRMED: " + plain);
                            }
                        } catch (RuntimeException e) {
                            missingUnresolved++;
                        }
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

        emit(unsound, missing, sampledMissing, sampledChecked, uiStatus, uiSize,
             resAxioms.size(), problems);
    }

    static int sigmaAxiomsMissing = 0, sigmaAxiomsChecked = 0, missingConfirmed = 0, missingUnresolved = 0;

    static final Set<ClassExpressionType> ALC_TYPES = EnumSet.of(ClassExpressionType.OWL_CLASS,
            ClassExpressionType.OBJECT_INTERSECTION_OF, ClassExpressionType.OBJECT_UNION_OF,
            ClassExpressionType.OBJECT_COMPLEMENT_OF, ClassExpressionType.OBJECT_SOME_VALUES_FROM,
            ClassExpressionType.OBJECT_ALL_VALUES_FROM);

    /** Whether ax is an ALC concept axiom (SubClassOf, EquivalentClasses, DisjointClasses of
     *  ALC class expressions over named roles) whose class and role names (other than
     *  owl:Thing and owl:Nothing) are all in the typed signature. */
    static boolean alcSigmaAxiom(OWLAxiom ax, Set<String> sigConcepts, Set<String> sigRoles) {
        AxiomType<?> t = ax.getAxiomType();
        if (t != AxiomType.SUBCLASS_OF && t != AxiomType.EQUIVALENT_CLASSES && t != AxiomType.DISJOINT_CLASSES)
            return false;
        if (!ax.getIndividualsInSignature().isEmpty() || !ax.getDataPropertiesInSignature().isEmpty()
                || !ax.getAnonymousIndividuals().isEmpty() || !ax.getDatatypesInSignature().isEmpty())
            return false;
        for (OWLClassExpression c : ax.getNestedClassExpressions()) {
            if (!ALC_TYPES.contains(c.getClassExpressionType())) return false;
            if (c instanceof OWLQuantifiedObjectRestriction
                    && ((OWLQuantifiedObjectRestriction) c).getProperty().isAnonymous()) return false;
        }
        for (OWLClass c : ax.getClassesInSignature())
            if (!c.isOWLThing() && !c.isOWLNothing() && !sigConcepts.contains(c.getIRI().toString())) return false;
        for (OWLObjectProperty r : ax.getObjectPropertiesInSignature())
            if (!sigRoles.contains(r.getIRI().toString())) return false;
        return true;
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

    /** Copies an OWL object with every anonymous individual replaced by its image under f, and
     *  everything else as it is (the OWL API's duplicator rebuilds a literal from its lexical
     *  form and datatype, which changes some literals, e.g. "a@b@"^^rdf:PlainLiteral). */
    static final class AnonRenamer extends OWLObjectDuplicator {
        final java.util.function.Function<OWLAnonymousIndividual, OWLAnonymousIndividual> f;

        AnonRenamer(OWLOntologyManager man, java.util.function.Function<OWLAnonymousIndividual, OWLAnonymousIndividual> f) {
            super(man);
            this.f = f;
        }

        @Override
        public OWLAnonymousIndividual visit(OWLAnonymousIndividual a) { return f.apply(a); }

        @Override
        public OWLLiteral visit(OWLLiteral l) { return l; }
    }

    /**
     * Replaces the time stamp of the annotation that the OWL API generates when it parses a
     * DisjointClasses axiom with one distinct operand C, e.g. DisjointClasses(A A): it creates
     *   DisjointClasses(Annotation(Annotation(rdfs:comment "GEN on TIME"^^xsd:string)
     *                              rdfs:comment "DisjointClasses(C) replaced by DisjointClasses(C owl:Thing)"^^xsd:string)
     *                   ... owl:Thing C)
     * where GEN is VersionInfo.getGeneratedByMessage() (e.g. "Generated by the OWL API (version
     * 5.1.7) https://github.com/owlcs/owlapi/") and TIME is the time of parsing in the default
     * SimpleDateFormat of the JVM (e.g. "12/13/26, 2:27 AM"); two parses of the same document
     * can differ in TIME. Exactly that annotation, on an axiom of exactly that form, with a TIME
     * that the default SimpleDateFormat formats back to itself, gets the fixed text stamp for
     * TIME (property, datatype, the other annotations and the axiom stay as they are);
     * everything else, other annotations with similar text included, stays exactly as it is.
     * stamp is chosen so that no literal of either ontology (at any place, nested annotations
     * included) is GEN + " on " + stamp: a normalised literal is then never equal to a literal
     * that was not normalised (e.g. one whose text is that of a normalised time stamp, which
     * would otherwise pass as a time of parsing), only to another normalised one.
     * Two different axioms can become equal by this, so the normalised axioms of a document
     * are kept as a list, and each axiom of ONTOLOGY is matched by at most one of RESULT (see
     * AnonMatcher.distinct).
     * Limitation: an explicit user annotation of exactly this form also loses its time.
     * The OWL API exposes the repaired axiom without its origin. Even a parser hook on
     * RESULT would see an ordinary explicit annotation for a repair written out by GeMo.
     */
    static final class Normaliser {
        final OWLDataFactory df;
        final String generated = org.semanticweb.owlapi.util.VersionInfo.getVersionInfo().getGeneratedByMessage() + " on ";
        final String stamp;

        @SafeVarargs
        Normaliser(OWLOntologyManager man, Collection<? extends OWLAxiom>... sources) {
            df = man.getOWLDataFactory();
            Set<String> literals = new HashSet<>();
            OWLObjectDuplicator collect = new OWLObjectDuplicator(man) {
                @Override
                public OWLLiteral visit(OWLLiteral l) {
                    literals.add(l.getLiteral());
                    return l;
                }
            };
            for (Collection<? extends OWLAxiom> axioms : sources)
                for (OWLAxiom ax : axioms) collect.duplicateObject(ax);
            int k = 0;
            while (literals.contains(generated + stampText(k))) k++;
            stamp = stampText(k);
        }

        static String stampText(int k) { return "<time of parsing" + (k == 0 ? "" : " " + k) + ">"; }

        static boolean isString(OWLAnnotationValue v) {
            return v instanceof OWLLiteral && !((OWLLiteral) v).hasLang()
                   && ((OWLLiteral) v).getDatatype().getIRI().equals(org.semanticweb.owlapi.vocab.OWL2Datatype.XSD_STRING.getIRI());
        }

        static boolean isTime(String t) {
            java.text.SimpleDateFormat f = new java.text.SimpleDateFormat();
            f.setLenient(false);
            java.text.ParsePosition pos = new java.text.ParsePosition(0);
            Date d = f.parse(t, pos);
            return d != null && pos.getIndex() == t.length() && f.format(d).equals(t);
        }

        OWLAxiom normalise(OWLAxiom ax) {
            if (!(ax instanceof OWLDisjointClassesAxiom)) return ax;
            List<OWLClassExpression> ops = ((OWLDisjointClassesAxiom) ax).getClassExpressionsAsList();
            if (ops.size() != 2 || !(ops.get(0).isOWLThing() || ops.get(1).isOWLThing())) return ax;
            OWLClassExpression c = ops.get(0).isOWLThing() ? ops.get(1) : ops.get(0);
            String replaced = "DisjointClasses(" + c + ") replaced by DisjointClasses(" + c + " owl:Thing)";
            List<OWLAnnotation> anns = new ArrayList<>();
            boolean changed = false;
            for (OWLAnnotation a : ax.getAnnotations()) {
                if (a.getProperty().isComment() && isString(a.getValue())
                    && ((OWLLiteral) a.getValue()).getLiteral().equals(replaced) && a.getAnnotations().size() == 1) {
                    OWLAnnotation g = a.getAnnotations().iterator().next();
                    String text = isString(g.getValue()) ? ((OWLLiteral) g.getValue()).getLiteral() : null;
                    if (g.getProperty().isComment() && g.getAnnotations().isEmpty() && text != null
                        && text.startsWith(generated) && isTime(text.substring(generated.length()))) {
                        OWLLiteral fixed = df.getOWLLiteral(generated + stamp, ((OWLLiteral) g.getValue()).getDatatype());
                        a = df.getOWLAnnotation(a.getProperty(), a.getValue(),
                                                Collections.singleton(df.getOWLAnnotation(g.getProperty(), fixed)));
                        changed = true;
                    }
                }
                anns.add(a);
            }
            return changed ? df.getOWLDisjointClassesAxiom(ops, anns) : ax;
        }

        <T extends OWLAxiom> List<OWLAxiom> all(Collection<T> axioms) {
            List<OWLAxiom> out = new ArrayList<>();
            for (OWLAxiom a : axioms) out.add(normalise(a));
            return out;
        }
    }

    /**
     * Which axioms of a list RES are not axioms of a list O, modulo the best injective renaming
     * of the anonymous individuals of RES into those of O: an axiom without anonymous
     * individuals must be in O itself; for the others, one renaming m is chosen for all of RES
     * together (m maps distinct individuals to distinct ones, so the sharing of blank nodes
     * between axioms is preserved in both directions), so as to leave as few axioms unmatched
     * as possible (branch and bound over the candidates of each axiom, i.e. the axioms of O
     * equal to it once every anonymous individual is replaced by one placeholder; the first
     * branch is the greedy choice). With distinct, each element of O is the match of at most one
     * axiom of RES (this only matters for axioms that the Normaliser made equal: two different
     * axioms never become equal under one injective renaming). The renamings of the individuals
     * of one axiom onto those of a candidate are searched individual by individual, each step
     * checked (see mappings), and a renamed axiom is matched only if it equals its candidate.
     * After NODE_LIMIT search nodes the best renaming found so far is used and incomplete is set
     * (the counts are upper bounds then).
     *
     * Pruning (see lowerBound): a branch is cut when the axioms already left unmatched plus the
     * later axioms that no completion of the current partial renaming can match reach the best
     * count found so far. This only cuts branches that cannot improve on the best count, so the
     * optimum of a complete search is unchanged; it makes the search polynomial when the
     * failure of later axioms does not depend on which of many equivalent renamings is chosen
     * (e.g. two axioms of RES sharing their blank nodes whose candidates in O share none).
     */
    static final class AnonMatcher {
        static final long NODE_LIMIT = 1_000_000;

        final List<OWLAxiom> unmatched = new ArrayList<>();
        boolean incomplete = false;   // the search was cut short or skipped some renamings
        private boolean aborted = false;

        private final OWLOntologyManager man;
        private final boolean distinct;
        private final List<OWLAxiom> oList;
        private final boolean[] used;    // with distinct: the elements of oList matched so far
        private final List<OWLAxiom> items = new ArrayList<>();
        private final List<List<Integer>> cands = new ArrayList<>();   // indices into oList
        private final Map<OWLAnonymousIndividual, OWLAnonymousIndividual> fwd = new HashMap<>(), bwd = new HashMap<>();
        private int best;
        private boolean[] bestMatched, matched;
        private long nodes = 0;
        private final Map<OWLAxiom, List<OWLAnonymousIndividual>> anonCache = new HashMap<>();
        private final Map<List<Object>, OWLAxiom> contextCache = new HashMap<>();
        private final OWLAnonymousIndividual placeholder, other;
        // Depth-first continuations in place of recursive calls. Resume the same
        // iterator after undoing each choice, preserving the order and NODE_LIMIT
        // of the search, even on a long chain of anonymous individuals.
        private final Deque<Runnable> steps = new ArrayDeque<>();

        AnonMatcher(OWLOntologyManager man, List<OWLAxiom> res, List<OWLAxiom> o, boolean distinct) {
            this.man = man;
            this.distinct = distinct;
            this.oList = o;
            this.used = new boolean[o.size()];
            placeholder = man.getOWLDataFactory().getOWLAnonymousIndividual("_:gemo-oracle-placeholder");
            other = man.getOWLDataFactory().getOWLAnonymousIndividual("_:gemo-oracle-other");
            AnonRenamer toPlaceholder = new AnonRenamer(man, a -> placeholder);
            Map<OWLAxiom, List<Integer>> index = new HashMap<>();
            Map<OWLAxiom, Integer> plain = new HashMap<>();   // axioms of O without individuals: multiplicity
            for (int k = 0; k < o.size(); k++) {
                OWLAxiom ax = o.get(k);
                if (!anons(ax).isEmpty())
                    index.computeIfAbsent(toPlaceholder.duplicateObject(ax), x -> new ArrayList<>()).add(k);
                else
                    plain.merge(ax, 1, Integer::sum);
            }
            List<OWLAxiom> withAnons = new ArrayList<>();
            for (OWLAxiom ax : res) {
                if (anons(ax).isEmpty()) {
                    Integer left = plain.get(ax);
                    if (left == null || left == 0) unmatched.add(ax);
                    else if (distinct) plain.put(ax, left - 1);
                    continue;
                }
                List<Integer> c = index.get(toPlaceholder.duplicateObject(ax));
                if (c == null) unmatched.add(ax);
                else withAnons.add(ax);
            }
            // order: breadth first over shared individuals, so that axioms constraining each
            // other are decided one after the other
            Map<OWLAnonymousIndividual, List<OWLAxiom>> byInd = new HashMap<>();
            for (OWLAxiom ax : withAnons)
                for (OWLAnonymousIndividual a : anons(ax)) byInd.computeIfAbsent(a, k -> new ArrayList<>()).add(ax);
            Set<OWLAxiom> seen = Collections.newSetFromMap(new IdentityHashMap<>());
            for (OWLAxiom start : withAnons) {
                if (!seen.add(start)) continue;
                Deque<OWLAxiom> queue = new ArrayDeque<>(Collections.singleton(start));
                while (!queue.isEmpty()) {
                    OWLAxiom ax = queue.poll();
                    items.add(ax);
                    cands.add(index.get(toPlaceholder.duplicateObject(ax)));
                    for (OWLAnonymousIndividual a : anons(ax))
                        for (OWLAxiom next : byInd.get(a))
                            if (seen.add(next)) queue.add(next);
                }
            }
            if (items.isEmpty()) return;
            best = items.size() + 1;
            matched = new boolean[items.size()];
            bestMatched = new boolean[items.size()];
            search(0, 0);
            while (!steps.isEmpty()) steps.pop().run();
            for (int i = 0; i < items.size(); i++)
                if (!bestMatched[i]) unmatched.add(items.get(i));
        }

        /** The distinct anonymous individuals of an axiom, annotations included. */
        List<OWLAnonymousIndividual> anons(OWLAxiom x) {
            return anonCache.computeIfAbsent(x, k -> {
                Set<OWLAnonymousIndividual> s = new LinkedHashSet<>();
                new AnonRenamer(man, a -> { s.add(a); return a; }).duplicateObject(k);
                return new ArrayList<>(s);
            });
        }

        private boolean tick() {
            if (++nodes > NODE_LIMIT) incomplete = aborted = true;
            return aborted;
        }

        private void search(int i, int cost) {
            if (cost >= best || aborted || tick()) return;
            if (i == items.size()) {
                best = cost;
                System.arraycopy(matched, 0, bestMatched, 0, matched.length);
                return;
            }
            if (cost + lowerBound(i, Collections.emptySet(), Collections.emptySet(), -1) >= best) return;
            candidates(i, cost, cands.get(i).iterator());
        }

        private void candidates(int i, int cost, Iterator<Integer> choices) {
            if (best == 0 || aborted) return;
            OWLAxiom ax = items.get(i);
            List<OWLAnonymousIndividual> mine = anons(ax);
            while (choices.hasNext()) {
                int ci = choices.next();
                if (distinct && used[ci]) continue;
                OWLAxiom cand = oList.get(ci);
                List<OWLAnonymousIndividual> theirs = anons(cand);
                if (theirs.size() != mine.size()) continue;
                // individuals of ax not renamed yet, and the individuals of cand free for them
                List<OWLAnonymousIndividual> free = new ArrayList<>(), targets = new ArrayList<>();
                boolean ok = true;
                for (OWLAnonymousIndividual a : mine)
                    if (!fwd.containsKey(a)) free.add(a);
                    else if (!theirs.contains(fwd.get(a))) ok = false;
                for (OWLAnonymousIndividual b : theirs)
                    if (!bwd.containsKey(b)) targets.add(b);
                if (!ok || free.size() != targets.size()) continue;
                // condition (5) of lowerBound for this candidate itself, before its renamings are
                // enumerated (and whether or not a best count exists yet): every renamed
                // individual has the same context in ax as its image in cand, and the free ones
                // the same multiset of contexts as the targets (a renaming of ax onto cand maps
                // the free individuals exactly onto the targets, see there). A necessary
                // condition: it only skips candidates that no renaming can match.
                for (OWLAnonymousIndividual a : mine)
                    if (fwd.containsKey(a) && !context(ax, a).equals(context(cand, fwd.get(a)))) ok = false;
                if (!ok || !sameContexts(ax, mine, cand, theirs, new HashSet<>(free), new HashSet<>(targets))) continue;
                steps.push(() -> candidates(i, cost, choices));
                mappings(i, cost, ax, ci, free, targets, 0);
                return;
            }
            steps.push(() -> search(i + 1, cost + 1));  // leave ax unmatched
        }

        /**
         * Extends the renaming (fwd, bwd) by mapping free.get(k), free.get(k+1), ... onto distinct
         * targets so that ax becomes its candidate oList[ci], and continues the search with each
         * such renaming. A step a -> b is taken only if a has the same context in ax as b in cand
         * (the axiom with that individual replaced by one placeholder and all others by another)
         * and the axioms agree so far: ax, with its renamed individuals renamed and the others
         * replaced by one placeholder, equals cand with the individuals not yet used replaced by
         * that placeholder. Once all are mapped, the renamed ax must equal cand (checked
         * explicitly: when ax had no free individual at all, no step checked anything).
         */
        private void mappings(int i, int cost, OWLAxiom ax, int ci, List<OWLAnonymousIndividual> free,
                              List<OWLAnonymousIndividual> targets, int k) {
            OWLAxiom cand = oList.get(ci);
            if (k == free.size()) {
                if (!new AnonRenamer(man, fwd::get).duplicateObject(ax).equals(cand)) return;
                matched[i] = true;
                if (distinct) used[ci] = true;
                steps.push(() -> {
                    matched[i] = false;
                    if (distinct) used[ci] = false;
                });
                steps.push(() -> search(i + 1, cost));
                return;
            }
            Set<OWLAnonymousIndividual> pending = new HashSet<>(free.subList(k, free.size())), open = new HashSet<>();
            for (OWLAnonymousIndividual b : targets) if (!bwd.containsKey(b)) open.add(b);
            if (cost + lowerBound(i + 1, pending, open, ci) >= best) return;
            tryTargets(i, cost, ax, ci, free, targets, k, targets.iterator());
        }

        private void tryTargets(int i, int cost, OWLAxiom ax, int ci, List<OWLAnonymousIndividual> free,
                                List<OWLAnonymousIndividual> targets, int k, Iterator<OWLAnonymousIndividual> choices) {
            if (best == 0 || aborted) return;
            OWLAxiom cand = oList.get(ci);
            OWLAnonymousIndividual a = free.get(k);
            while (choices.hasNext()) {
                OWLAnonymousIndividual b = choices.next();
                if (bwd.containsKey(b) || !context(ax, a).equals(context(cand, b))) continue;
                if (tick()) return;
                fwd.put(a, b);
                bwd.put(b, a);
                OWLAxiom left = new AnonRenamer(man, x -> fwd.containsKey(x) ? fwd.get(x) : other).duplicateObject(ax);
                OWLAxiom right = new AnonRenamer(man, y -> bwd.containsKey(y) ? y : other).duplicateObject(cand);
                if (left.equals(right)) {
                    steps.push(() -> {
                        fwd.remove(a);
                        bwd.remove(b);
                        tryTargets(i, cost, ax, ci, free, targets, k, choices);
                    });
                    steps.push(() -> mappings(i, cost, ax, ci, free, targets, k + 1));
                    return;
                }
                fwd.remove(a);
                bwd.remove(b);
            }
        }

        /**
         * A lower bound on the number of axioms items[from..] left unmatched by any completion of
         * the current renaming (fwd, bwd) in which the individuals pending (those of the axiom
         * being matched that are not renamed yet) are mapped onto the individuals open (the
         * remaining ones of its candidate, reserved when distinct), |pending| = |open|: the number
         * of those axioms without a candidate c meeting these necessary conditions for
         * items[j] = m(c) with m extending (fwd, bwd) bijectively on the axiom's individuals:
         *   (1) c has as many individuals as items[j] (and is not used/reserved, with distinct);
         *   (2) every renamed individual a of items[j] has fwd(a) among those of c;
         *   (3) every individual b of c with bwd(b) defined has bwd(b) among those of items[j]
         *       (m is injective, so b = m(a') with a' in items[j]);
         *   (4) |individuals of c in open| = |individuals of items[j] in pending|: the pending
         *       ones are mapped exactly onto open, and every other individual of items[j] is
         *       mapped outside open (already renamed ones are, as open is not in bwd; later ones
         *       get images not in bwd at that time, and open is in bwd by then).
         *   (5) contexts (see context): every renamed individual a of items[j] has the same
         *       context in items[j] as fwd(a) in c; the individuals of items[j] in pending have
         *       the same multiset of contexts as those of c in open; and the other individuals
         *       of items[j] (neither renamed nor pending) the same multiset as the individuals
         *       of c neither in bwd nor in open. Proof: m is a bijection from the individuals of
         *       items[j] onto those of c, so context(m(items[j]), m(a)) = context(items[j], a)
         *       (replacing m(a) by one placeholder and every other m(x), x != a, by the other
         *       gives what replacing a and x gives); m maps the pending ones onto c's in open
         *       (4), and the others not renamed onto c's individuals neither in open nor in bwd
         *       (by (3) c's individuals in bwd are the images of the renamed ones of items[j]).
         *       (5) refines the counts of (4); e.g. one individual distinguished by its
         *       annotation in two axioms of RES that can only go to different individuals in O
         *       is detected before its interchangeable companions are permuted.
         * Computed only once a complete renaming has been found (best <= items.size()), as the
         * bound can only cut branches against a best count.
         */
        private int lowerBound(int from, Set<OWLAnonymousIndividual> pending, Set<OWLAnonymousIndividual> open, int reserved) {
            if (best > items.size()) return 0;
            int n = 0;
            for (int j = from; j < items.size(); j++) {
                List<OWLAnonymousIndividual> mine = anons(items.get(j));
                Set<OWLAnonymousIndividual> mineSet = new HashSet<>(mine);
                int inPending = 0;
                for (OWLAnonymousIndividual a : mine) if (pending.contains(a)) inPending++;
                boolean possible = false;
                for (int ci : cands.get(j)) {
                    if (distinct && (used[ci] || ci == reserved)) continue;
                    List<OWLAnonymousIndividual> theirs = anons(oList.get(ci));
                    if (theirs.size() != mine.size()) continue;
                    boolean ok = true;
                    OWLAxiom c = oList.get(ci);
                    Set<OWLAnonymousIndividual> theirSet = new HashSet<>(theirs);
                    for (OWLAnonymousIndividual a : mine)
                        if (fwd.containsKey(a) && (!theirSet.contains(fwd.get(a))
                                                   || !context(items.get(j), a).equals(context(c, fwd.get(a))))) {
                            ok = false;
                            break;
                        }
                    int inOpen = 0;
                    for (OWLAnonymousIndividual b : theirs) {
                        if (!ok) break;
                        if (bwd.containsKey(b) && !mineSet.contains(bwd.get(b))) ok = false;
                        if (open.contains(b)) inOpen++;
                    }
                    if (ok && inOpen == inPending && sameContexts(items.get(j), mine, c, theirs, pending, open)) {
                        possible = true;
                        break;
                    }
                }
                if (!possible) n++;
            }
            return n;
        }

        /**
         * Condition (5) of lowerBound for the individuals not renamed: the multisets of the
         * contexts of mine in pending and of theirs in open are equal, and so are those of the
         * other individuals of mine not in fwd and of theirs not in bwd.
         */
        private boolean sameContexts(OWLAxiom ax, List<OWLAnonymousIndividual> mine, OWLAxiom c,
                                     List<OWLAnonymousIndividual> theirs, Set<OWLAnonymousIndividual> pending,
                                     Set<OWLAnonymousIndividual> open) {
            Map<OWLAxiom, Integer> inPending = new HashMap<>(), later = new HashMap<>();
            for (OWLAnonymousIndividual a : mine)
                if (pending.contains(a)) inPending.merge(context(ax, a), 1, Integer::sum);
                else if (!fwd.containsKey(a)) later.merge(context(ax, a), 1, Integer::sum);
            for (OWLAnonymousIndividual b : theirs)
                if (open.contains(b)) inPending.merge(context(c, b), -1, Integer::sum);
                else if (!bwd.containsKey(b)) later.merge(context(c, b), -1, Integer::sum);
            for (int v : inPending.values()) if (v != 0) return false;
            for (int v : later.values()) if (v != 0) return false;
            return true;
        }

        /** The axiom with the individual a replaced by one placeholder and all others by another. */
        private OWLAxiom context(OWLAxiom ax, OWLAnonymousIndividual a) {
            return contextCache.computeIfAbsent(Arrays.asList(ax, a),
                    k -> new AnonRenamer(man, x -> x.equals(a) ? placeholder : other).duplicateObject(ax));
        }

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

    /** Appends the fields of the subset check (3) to the JSON object. */
    static java.util.function.Consumer<StringBuilder> subsetFields = sb -> {};

    static void emit(int unsound, int missing, int sampledMissing, int sampledChecked,
                     String uiStatus, int uiSize, int resultSize, List<String> problems) {
        StringBuilder sb = new StringBuilder();
        sb.append("{\"unsound\":").append(unsound)
          .append(",\"missing\":").append(missing)
          .append(",\"sampled_missing\":").append(sampledMissing)
          .append(",\"sampled_checked\":").append(sampledChecked)
          .append(",\"sigma_axioms_missing\":").append(sigmaAxiomsMissing)
          .append(",\"sigma_axioms_checked\":").append(sigmaAxiomsChecked)
          .append(",\"missing_confirmed\":").append(missingConfirmed)
          .append(",\"missing_unresolved\":").append(missingUnresolved);
        subsetFields.accept(sb);
        sb.append(",\"ui_status\":\"").append(esc(uiStatus)).append("\"")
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
