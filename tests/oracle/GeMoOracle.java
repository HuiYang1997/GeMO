import java.io.File;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.*;

import org.semanticweb.HermiT.ReasonerFactory;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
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
 *   (3) with --subset:  RESULT is a subset of ONTOLOGY (deductive module).
 * Prints one JSON object on the last line of stdout.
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

        // signature file: line 1 concept names, line 2 role names (space separated)
        List<String> lines = Files.readAllLines(Paths.get(sigPath));
        Set<String> sigNames = new HashSet<>();
        for (int i = 0; i < Math.min(2, lines.size()); i++)
            for (String t : lines.get(i).trim().split("\\s+"))
                if (!t.isEmpty()) sigNames.add(t);

        Set<OWLEntity> toForget = new HashSet<>();
        for (OWLClass c : ont.getClassesInSignature())
            if (!c.isOWLThing() && !c.isOWLNothing() && !sigNames.contains(c.getIRI().toString()))
                toForget.add(c);
        for (OWLObjectProperty p : ont.getObjectPropertiesInSignature())
            if (!sigNames.contains(p.getIRI().toString())) toForget.add(p);

        List<String> problems = new ArrayList<>();

        // (1) soundness
        OWLReasoner rO = new ReasonerFactory().createReasoner(ont);
        int unsound = 0;
        for (OWLAxiom ax : res.getLogicalAxioms()) {
            if (!rO.isEntailed(ax)) {
                unsound++;
                if (problems.size() < 10) problems.add("NOT_ENTAILED_BY_O: " + ax);
            }
        }

        // (3) subset
        int notInO = 0;
        if (subset) {
            Set<OWLAxiom> oAx = new HashSet<>();
            for (OWLAxiom a : ont.getLogicalAxioms()) oAx.add(a.getAxiomWithoutAnnotations());
            for (OWLAxiom ax : res.getLogicalAxioms())
                if (!oAx.contains(ax.getAxiomWithoutAnnotations())) {
                    notInO++;
                    if (problems.size() < 10) problems.add("NOT_IN_O: " + ax);
                }
        }

        // (2) completeness w.r.t. LETHE's uniform interpolant
        String uiStatus = "ok";
        int missing = 0, uiSize = -1;
        try {
            OWLOntology ui = new AlchTBoxForgetter().forget(ont, toForget);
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
        } catch (Throwable t) {
            uiStatus = "ui_error:" + t.getClass().getSimpleName();
        }

        // (4) independent sampled check: small Sigma-axioms C <= D over a pool of
        //     Sigma-concepts; every one entailed by ONTOLOGY must be entailed by RESULT.
        int sampledMissing = 0, sampledChecked = 0;
        {
            List<OWLClassExpression> atoms = new ArrayList<>();
            List<OWLObjectProperty> roles = new ArrayList<>();
            for (String n : sigNames) {
                IRI iri = IRI.create(n);
                if (ont.containsClassInSignature(iri)) atoms.add(df.getOWLClass(iri));
                if (ont.containsObjectPropertyInSignature(iri)) roles.add(df.getOWLObjectProperty(iri));
            }
            List<OWLClassExpression> lits = new ArrayList<>();
            for (OWLClassExpression a : atoms) { lits.add(a); lits.add(df.getOWLObjectComplementOf(a)); }
            List<OWLClassExpression> pool = new ArrayList<>(lits);
            pool.add(df.getOWLThing());
            pool.add(df.getOWLNothing());
            List<OWLClassExpression> fillers = new ArrayList<>(lits);
            fillers.add(df.getOWLThing());
            fillers.add(df.getOWLNothing());
            for (OWLObjectProperty r : roles)
                for (OWLClassExpression f : fillers) {
                    pool.add(df.getOWLObjectSomeValuesFrom(r, f));
                    pool.add(df.getOWLObjectAllValuesFrom(r, f));
                    for (OWLClassExpression g : fillers)
                        if (f != g && lits.contains(f) && lits.contains(g)) {
                            pool.add(df.getOWLObjectSomeValuesFrom(r, df.getOWLObjectIntersectionOf(f, g)));
                            pool.add(df.getOWLObjectAllValuesFrom(r, df.getOWLObjectUnionOf(f, g)));
                        }
                }
            List<OWLClassExpression> lhs = new ArrayList<>(pool);
            for (int i = 0; i < atoms.size(); i++)
                for (int j = i + 1; j < atoms.size(); j++)
                    lhs.add(df.getOWLObjectIntersectionOf(atoms.get(i), atoms.get(j)));
            OWLReasoner rM2 = new ReasonerFactory().createReasoner(res);
            int budget = 4000;
            outer:
            for (OWLClassExpression c : lhs)
                for (OWLClassExpression d : pool) {
                    if (c.equals(d) || d.isOWLThing() || c.isOWLNothing()) continue;
                    if (budget-- <= 0) break outer;
                    OWLAxiom ax = df.getOWLSubClassOfAxiom(c, d);
                    sampledChecked++;
                    if (rO.isEntailed(ax) && !rM2.isEntailed(ax)) {
                        sampledMissing++;
                        if (problems.size() < 10) problems.add("SAMPLED_SIGMA_ENTAILMENT_LOST: " + ax);
                    }
                }
        }

        StringBuilder sb = new StringBuilder();
        sb.append("{\"unsound\":").append(unsound)
          .append(",\"missing\":").append(missing)
          .append(",\"sampled_missing\":").append(sampledMissing)
          .append(",\"sampled_checked\":").append(sampledChecked)
          .append(",\"not_in_O\":").append(notInO)
          .append(",\"ui_status\":\"").append(uiStatus).append("\"")
          .append(",\"ui_size\":").append(uiSize)
          .append(",\"result_size\":").append(res.getLogicalAxiomCount())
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
