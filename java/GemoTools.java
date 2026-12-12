import java.io.File;
import java.io.FileOutputStream;
import java.io.OutputStream;
import java.io.PrintWriter;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.List;

import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.formats.FunctionalSyntaxDocumentFormat;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLEntity;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;
import org.semanticweb.owlapi.model.parameters.Imports;
import org.semanticweb.owlapi.util.OWLEntityRenamer;

/**
 * Helper for GeMo's deductive module (compiled against gemo/jars/Ont2clauses.jar, which bundles
 * OWL API 5 and the normaliser).
 *
 * <pre>
 * java -cp Ont2clauses.jar:gemo-tools.jar GemoTools split-normalise ONTOLOGY OUT_DIR
 * </pre>
 *
 * For the i-th logical axiom of ONTOLOGY (axioms ordered by their string form) writes
 * OUT_DIR/axiom_i.owl (the axiom alone, OWL functional syntax) and OUT_DIR/axiom_i.cl (its
 * clausal normal form, produced by the same normaliser that GeMo applies to the whole ontology),
 * and finally OUT_DIR/count.txt with the number of axioms. GeMo uses this to map the clauses of
 * cl(O) used in the deductive module back to the axioms of O that they come from.
 *
 * <pre>
 * java -cp Ont2clauses.jar:gemo-tools.jar GemoTools escape ONTOLOGY OUT
 * </pre>
 *
 * The normaliser prints class names and its own definers (_D1) and role literals (Er._D1) in
 * one text format, so a class whose IRI looks like one of these (for example the relative IRI
 * _D1) cannot be told apart from them. If the imports closure of ONTOLOGY has such classes, they
 * are renamed to fresh IRIs urn:gemo:escaped:N (not used in the ontology), the flattened result is
 * written to OUT (OWL functional syntax), and every renaming is written to OUT.map as a line
 * "urn:gemo:escaped:N TAB original-IRI". OUT.map is always written (empty if nothing is renamed).
 */
public class GemoTools {

    public static void main(String[] args) throws Exception {
        if (args.length == 3 && args[0].equals("split-normalise")) {
            splitNormalise(new File(args[1]), new File(args[2]));
        } else if (args.length == 3 && args[0].equals("escape")) {
            escape(new File(args[1]), new File(args[2]));
        } else {
            System.err.println("usage: GemoTools split-normalise ONTOLOGY OUT_DIR | escape ONTOLOGY OUT");
            System.exit(2);
        }
    }

    static void splitNormalise(File ontology, File outDir) throws Exception {
        outDir.mkdirs();
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        OWLOntology ont = man.loadOntologyFromOntologyDocument(ontology);
        // logical axioms of the imports closure, with their annotations: the whole-ontology
        // normaliser follows imports too, and dm must consist of axioms exactly as in O
        List<OWLAxiom> axioms = new ArrayList<>();
        for (OWLAxiom ax : ont.getLogicalAxioms(Imports.INCLUDED)) {
            axioms.add(ax);
        }
        Collections.sort(axioms, Comparator.comparing(Object::toString));
        for (int i = 0; i < axioms.size(); i++) {
            OWLOntologyManager m = OWLManager.createOWLOntologyManager();
            OWLOntology single = m.createOntology();
            m.addAxiom(single, axioms.get(i));
            File owl = new File(outDir, "axiom_" + i + ".owl");
            try (OutputStream out = new FileOutputStream(owl)) {
                m.saveOntology(single, new FunctionalSyntaxDocumentFormat(), out);
            }
            File cl = new File(outDir, "axiom_" + i + ".cl");
            owlapi.tutorial.msc.UI_ForAllConcept.main(new String[] {owl.getPath(), cl.getPath()});
        }
        try (PrintWriter w = new PrintWriter(new File(outDir, "count.txt"), StandardCharsets.UTF_8.name())) {
            w.println(axioms.size());
        }
    }

    static final java.util.regex.Pattern CLASHES =
            java.util.regex.Pattern.compile("^(_D[0-9]+|[EA].*\\._D[0-9]+)$");

    static void escape(File ontology, File out) throws Exception {
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        OWLOntology ont = man.loadOntologyFromOntologyDocument(ontology);
        // the mapping file is always written (empty = nothing renamed), so a caller can never
        // pick up the result of an earlier run
        File mapFile = new File(out.getPath() + ".map");
        out.delete();
        List<OWLClass> clashing = new ArrayList<>();
        for (OWLClass c : ont.getClassesInSignature(Imports.INCLUDED)) {
            if (CLASHES.matcher(c.getIRI().toString()).matches()) {
                clashing.add(c);
            }
        }
        if (clashing.isEmpty()) {
            try (PrintWriter w = new PrintWriter(mapFile, StandardCharsets.UTF_8.name())) {
                w.print("");
            }
            return;
        }
        // every IRI already used in the imports closure (entities of any type, annotation subjects
        // and values): the aliases must be fresh, otherwise a renamed class would be merged with an
        // existing entity, and the restoration, which rewrites every alias IRI, would rename it too
        java.util.Set<String> occupied = new java.util.HashSet<>();
        for (OWLEntity e : ont.getSignature(Imports.INCLUDED)) {
            occupied.add(e.getIRI().toString());
        }
        for (OWLAxiom ax : ont.getAxioms(Imports.INCLUDED)) {
            if (ax instanceof org.semanticweb.owlapi.model.OWLAnnotationAssertionAxiom) {
                org.semanticweb.owlapi.model.OWLAnnotationAssertionAxiom a =
                        (org.semanticweb.owlapi.model.OWLAnnotationAssertionAxiom) ax;
                if (a.getSubject() instanceof IRI) {
                    occupied.add(a.getSubject().toString());
                }
                a.getValue().asIRI().ifPresent(i -> occupied.add(i.toString()));
            }
            for (org.semanticweb.owlapi.model.OWLAnnotation an : ax.getAnnotations()) {
                an.getValue().asIRI().ifPresent(i -> occupied.add(i.toString()));
            }
        }
        Collections.sort(clashing, Comparator.comparing(c -> c.getIRI().toString()));
        java.util.Map<OWLEntity, IRI> renaming = new java.util.HashMap<>();
        StringBuilder mapping = new StringBuilder();
        int next = 1;
        for (OWLClass c : clashing) {
            String candidate;
            do {
                candidate = "urn:gemo:escaped:" + (next++);
            } while (occupied.contains(candidate));
            occupied.add(candidate);
            IRI fresh = IRI.create(candidate);
            renaming.put(c, fresh);
            mapping.append(fresh).append('\t').append(c.getIRI()).append('\n');
        }
        // flatten the imports closure so that imported occurrences are renamed as well
        if (!ont.getImports().isEmpty()) {
            OWLOntology flat = man.createOntology();
            for (OWLAxiom ax : ont.getAxioms(Imports.INCLUDED)) {
                man.addAxiom(flat, ax);
            }
            ont = flat;
        }
        OWLEntityRenamer renamer = new OWLEntityRenamer(man, Collections.singleton(ont));
        man.applyChanges(renamer.changeIRI(renaming));
        try (OutputStream o = new FileOutputStream(out)) {
            man.saveOntology(ont, new FunctionalSyntaxDocumentFormat(), o);
        }
        try (PrintWriter w = new PrintWriter(mapFile, StandardCharsets.UTF_8.name())) {
            w.print(mapping);
        }
    }
}
