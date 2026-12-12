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
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;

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
 */
public class GemoTools {

    public static void main(String[] args) throws Exception {
        if (args.length == 3 && args[0].equals("split-normalise")) {
            splitNormalise(new File(args[1]), new File(args[2]));
        } else {
            System.err.println("usage: GemoTools split-normalise ONTOLOGY OUT_DIR");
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
}
