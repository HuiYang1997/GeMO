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
 * _D1) cannot be told apart from them. If ONTOLOGY has such classes, they are renamed to
 * urn:gemo:escaped:N, the result is written to OUT (OWL functional syntax) and every renaming
 * to OUT.map as a line "urn:gemo:escaped:N TAB original-IRI". Otherwise nothing is written.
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
        List<OWLAxiom> axioms = new ArrayList<>();
        for (OWLAxiom ax : ont.getLogicalAxioms()) {
            axioms.add(ax.getAxiomWithoutAnnotations());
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
        List<OWLClass> clashing = new ArrayList<>();
        for (OWLClass c : ont.getClassesInSignature()) {
            if (CLASHES.matcher(c.getIRI().toString()).matches()) {
                clashing.add(c);
            }
        }
        if (clashing.isEmpty()) {
            return;
        }
        Collections.sort(clashing, Comparator.comparing(c -> c.getIRI().toString()));
        java.util.Map<OWLEntity, IRI> renaming = new java.util.HashMap<>();
        StringBuilder mapping = new StringBuilder();
        for (int i = 0; i < clashing.size(); i++) {
            IRI fresh = IRI.create("urn:gemo:escaped:" + (i + 1));
            renaming.put(clashing.get(i), fresh);
            mapping.append(fresh).append('\t').append(clashing.get(i).getIRI()).append('\n');
        }
        OWLEntityRenamer renamer = new OWLEntityRenamer(man, Collections.singleton(ont));
        man.applyChanges(renamer.changeIRI(renaming));
        try (OutputStream o = new FileOutputStream(out)) {
            man.saveOntology(ont, new FunctionalSyntaxDocumentFormat(), o);
        }
        try (PrintWriter w = new PrintWriter(new File(out.getPath() + ".map"), StandardCharsets.UTF_8.name())) {
            w.print(mapping);
        }
    }
}
