import java.io.BufferedWriter;
import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.FileOutputStream;
import java.io.OutputStream;
import java.io.OutputStreamWriter;
import java.io.PrintWriter;
import java.io.Writer;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.regex.Pattern;

import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.functional.renderer.FunctionalSyntaxObjectRenderer;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLEntity;
import org.semanticweb.owlapi.model.OWLObjectProperty;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;
import org.semanticweb.owlapi.model.parameters.Imports;
import org.semanticweb.owlapi.util.DefaultPrefixManager;
import org.semanticweb.owlapi.util.OWLEntityRenamer;

/**
 * OWL API helper of GeMo (compiled against gemo/jars/Ont2clauses.jar, which bundles OWL API 5
 * and the normaliser). Strings that may contain arbitrary characters (IRIs, paths) are written
 * as hex-encoded UTF-8, so that the files can be read line by line.
 *
 * <pre>
 * java -cp Ont2clauses.jar:gemo-tools.jar GemoTools snapshot ONTOLOGY SIGNATURE OUT_DIR
 * </pre>
 *
 * Reads ONTOLOGY (and its imports) once and writes, in OUT_DIR:
 * <ul>
 * <li>snapshot.owl: the logical and non-logical axioms of the imports closure, flattened into one
 * ontology (OWL functional syntax). GeMo reads only this snapshot afterwards (normalisation, the
 * split for dm and dm itself), so all results belong to one version of the input.</li>
 * <li>snapshot.map: the normaliser prints class names, its definers (_D1) and role literals
 * (Er._D1) in one text format, "[+Er._D1, -A]", which GeMo reads line by line and splits at ", ".
 * Classes and object properties whose IRI would not be read back as the same name (see
 * {@link #unsafeClass} and {@link #unsafeRole}) are renamed in the snapshot to fresh IRIs; every
 * renaming is a line "C|R TAB alias TAB hex(original IRI)". The aliases are PREFIX + N with a
 * PREFIX (urn:gemo:escaped:, urn:gemo:escaped-2:, ...) that occurs nowhere in the serialised
 * snapshot nor in the signature file, so they are fresh for every IRI and literal in the
 * input.</li>
 * <li>signature.txt: the typed signature of the imports closure (original IRIs): lines
 * "C TAB hex(class IRI)" and "R TAB hex(object property IRI)".</li>
 * <li>documents.txt: hex(local path) of every document of the imports closure that is a
 * file.</li>
 * </ul>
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
 * java -cp Ont2clauses.jar:gemo-tools.jar GemoTools write-module SPLIT_DIR INDICES MAP OUT
 * </pre>
 *
 * Writes the deductive module: the axioms SPLIT_DIR/axiom_i.owl for the indices i listed in the
 * file INDICES (one per line), with the renamings of the snapshot (file MAP, as written by
 * snapshot) undone on the OWL objects, to OUT (OWL functional syntax), and the number of its
 * logical axioms to OUT.count.
 */
public class GemoTools {

    public static void main(String[] args) throws Exception {
        if (args.length == 4 && args[0].equals("snapshot")) {
            snapshot(new File(args[1]), new File(args[2]), new File(args[3]));
        } else if (args.length == 3 && args[0].equals("split-normalise")) {
            splitNormalise(new File(args[1]), new File(args[2]));
        } else if (args.length == 5 && args[0].equals("write-module")) {
            writeModule(new File(args[1]), new File(args[2]), new File(args[3]), new File(args[4]));
        } else {
            System.err.println("usage: GemoTools snapshot ONTOLOGY SIGNATURE OUT_DIR"
                    + " | split-normalise ONTOLOGY OUT_DIR | write-module SPLIT_DIR INDICES MAP OUT");
            System.exit(2);
        }
    }

    // ------------------------------------------------------------------ names in the clause text

    /*
     * How GeMo (gemo/hypergraph_ont.py, load / load_one_line) reads a clause file: lines are split
     * at \n and \r (Python's universal newlines); a line, its body inside [ ] and every literal are
     * stripped of " \t\r\n"; the body is split at ", "; a literal is a definer if it matches
     * ^_D[0-9]+$ and a role literal if it matches ^[EA](.+)\._D[0-9]+$, where Python's '.' matches
     * every character except \n. A name that contains none of \n, \r and ", " is thus always one
     * piece of one line; the patterns below (DOTALL: '.' matches every character, as Python's does
     * on such names) recognise exactly the class names that Python would take for a definer or a
     * role literal.
     */
    static final Pattern DEFINER_OR_ROLE_LITERAL = Pattern.compile("_D[0-9]+|[EA].+\\._D[0-9]+", Pattern.DOTALL);

    static boolean breaksClauseText(String name) {
        return name.indexOf('\n') >= 0 || name.indexOf('\r') >= 0 || name.contains(", ");
    }

    /** A class name that would not be read back as the same class name. */
    static boolean unsafeClass(String iri) {
        return breaksClauseText(iri)
                || iri.endsWith(" ") || iri.endsWith("\t")   // stripped at the end of a literal
                || DEFINER_OR_ROLE_LITERAL.matcher(iri).matches();
    }

    /** A role name r that would not be read back from "Er._D1" as r. */
    static boolean unsafeRole(String iri) {
        return breaksClauseText(iri) || iri.isEmpty();
    }

    // ------------------------------------------------------------------ helpers

    static final char[] HEX = "0123456789abcdef".toCharArray();

    static String hex(String s) {
        byte[] b = s.getBytes(StandardCharsets.UTF_8);
        char[] out = new char[2 * b.length];
        for (int i = 0; i < b.length; i++) {
            out[2 * i] = HEX[(b[i] >> 4) & 15];
            out[2 * i + 1] = HEX[b[i] & 15];
        }
        return new String(out);
    }

    static String unhex(String h) {
        byte[] b = new byte[h.length() / 2];
        for (int i = 0; i < b.length; i++) {
            b[i] = (byte) Integer.parseInt(h.substring(2 * i, 2 * i + 2), 16);
        }
        return new String(b, StandardCharsets.UTF_8);
    }

    /**
     * Writes the axioms as an anonymous ontology in OWL functional syntax, each axiom rendered by
     * the OWL API's functional-syntax renderer. (saveOntology adds comments "# Class: IRI" whose
     * IRI is not escaped: an IRI with a line break makes the rest of the comment OWL text.)
     */
    static void write(OWLOntology ont, java.util.Collection<OWLAxiom> axioms, OutputStream out) throws Exception {
        DefaultPrefixManager prefixes = new DefaultPrefixManager();
        Writer w = new BufferedWriter(new OutputStreamWriter(out, StandardCharsets.UTF_8));
        for (Map.Entry<String, String> p : new java.util.TreeMap<>(prefixes.getPrefixName2PrefixMap()).entrySet()) {
            w.write("Prefix(" + p.getKey() + "=<" + p.getValue() + ">)\n");
        }
        w.write("\nOntology(\n");
        FunctionalSyntaxObjectRenderer renderer = new FunctionalSyntaxObjectRenderer(ont, w);
        renderer.setPrefixManager(prefixes);
        for (OWLAxiom ax : axioms) {
            ax.accept(renderer);
            w.write("\n");
        }
        w.write(")\n");
        w.flush();
    }

    static PrintWriter writer(File f) throws Exception {
        return new PrintWriter(f, StandardCharsets.UTF_8.name());
    }

    // ------------------------------------------------------------------ snapshot

    static void snapshot(File ontology, File signature, File outDir) throws Exception {
        outDir.mkdirs();
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        OWLOntology ont = man.loadOntologyFromOntologyDocument(ontology);

        try (PrintWriter w = writer(new File(outDir, "documents.txt"))) {
            for (OWLOntology o : ont.getImportsClosure()) {
                IRI doc = man.getOntologyDocumentIRI(o);
                if (doc != null && "file".equalsIgnoreCase(doc.getScheme())) {
                    try {
                        w.println(hex(new File(doc.toURI()).getAbsolutePath()));
                    } catch (IllegalArgumentException e) {
                        // not a local path
                    }
                }
            }
        }
        try (PrintWriter w = writer(new File(outDir, "signature.txt"))) {
            for (OWLClass c : ont.getClassesInSignature(Imports.INCLUDED)) {
                w.println("C\t" + hex(c.getIRI().toString()));
            }
            for (OWLObjectProperty p : ont.getObjectPropertiesInSignature(Imports.INCLUDED)) {
                w.println("R\t" + hex(p.getIRI().toString()));
            }
        }

        // one flattened copy of the imports closure; the original documents are not read again
        OWLOntology flat = man.createOntology();
        man.addAxioms(flat, ont.getAxioms(Imports.INCLUDED));
        ByteArrayOutputStream text = new ByteArrayOutputStream();
        write(flat, flat.getAxioms(), text);

        List<OWLEntity> unsafe = new ArrayList<>();
        for (OWLClass c : flat.getClassesInSignature()) {
            if (unsafeClass(c.getIRI().toString())) {
                unsafe.add(c);
            }
        }
        for (OWLObjectProperty p : flat.getObjectPropertiesInSignature()) {
            if (unsafeRole(p.getIRI().toString())) {
                unsafe.add(p);
            }
        }
        File out = new File(outDir, "snapshot.owl");
        File mapFile = new File(outDir, "snapshot.map");
        if (unsafe.isEmpty()) {
            try (OutputStream o = new FileOutputStream(out)) {
                text.writeTo(o);
            }
            try (PrintWriter w = writer(mapFile)) {
                w.print("");
            }
            return;
        }

        // aliases: a prefix that occurs nowhere in the input (any IRI, literal or annotation of
        // the closure, as serialised, and the signature file), so no alias equals an IRI of the
        // input or a name of the signature
        String all = text.toString(StandardCharsets.UTF_8.name());
        String sig = signature.isFile() ? new String(Files.readAllBytes(signature.toPath()), StandardCharsets.UTF_8) : "";
        String prefix = "urn:gemo:escaped:";
        for (int k = 2; all.contains(prefix) || sig.contains(prefix); k++) {
            prefix = "urn:gemo:escaped-" + k + ":";
        }
        all = null;
        text = null;

        Collections.sort(unsafe, Comparator.comparing((OWLEntity e) -> e.isOWLClass() ? 0 : 1)
                .thenComparing(e -> e.getIRI().toString()));
        Map<OWLEntity, IRI> renaming = new HashMap<>();
        StringBuilder mapping = new StringBuilder();
        int next = 1;
        for (OWLEntity e : unsafe) {
            IRI fresh = IRI.create(prefix + (next++));
            renaming.put(e, fresh);
            mapping.append(e.isOWLClass() ? 'C' : 'R').append('\t').append(fresh).append('\t')
                    .append(hex(e.getIRI().toString())).append('\n');
        }
        OWLEntityRenamer renamer = new OWLEntityRenamer(man, Collections.singleton(flat));
        man.applyChanges(renamer.changeIRI(renaming));
        try (OutputStream o = new FileOutputStream(out)) {
            write(flat, flat.getAxioms(), o);
        }
        try (PrintWriter w = writer(mapFile)) {
            w.print(mapping);
        }
        System.err.println("renamed " + unsafe.size() + " name(s) that the clause format cannot represent");
    }

    // ------------------------------------------------------------------ split-normalise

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
                write(single, single.getAxioms(), out);
            }
            File cl = new File(outDir, "axiom_" + i + ".cl");
            owlapi.tutorial.msc.UI_ForAllConcept.main(new String[] {owl.getPath(), cl.getPath()});
        }
        try (PrintWriter w = writer(new File(outDir, "count.txt"))) {
            w.println(axioms.size());
        }
    }

    // ------------------------------------------------------------------ write-module

    static void writeModule(File splitDir, File indices, File mapFile, File out) throws Exception {
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        OWLDataFactory df = man.getOWLDataFactory();
        OWLOntology module = man.createOntology();
        for (String line : Files.readAllLines(indices.toPath(), StandardCharsets.UTF_8)) {
            if (line.trim().isEmpty()) {
                continue;
            }
            File f = new File(splitDir, "axiom_" + Integer.parseInt(line.trim()) + ".owl");
            OWLOntology single = man.loadOntologyFromOntologyDocument(f);
            man.addAxioms(module, single.getLogicalAxioms());
            man.removeOntology(single);
        }
        Map<OWLEntity, IRI> back = new HashMap<>();
        for (String line : Files.readAllLines(mapFile.toPath(), StandardCharsets.UTF_8)) {
            if (line.isEmpty()) {
                continue;
            }
            String[] f = line.split("\t", 3);
            IRI alias = IRI.create(f[1]);
            OWLEntity e = f[0].equals("C") ? df.getOWLClass(alias) : df.getOWLObjectProperty(alias);
            back.put(e, IRI.create(unhex(f[2])));
        }
        if (!back.isEmpty()) {
            OWLEntityRenamer renamer = new OWLEntityRenamer(man, Collections.singleton(module));
            man.applyChanges(renamer.changeIRI(back));
        }
        List<OWLAxiom> axioms = new ArrayList<>();
        for (OWLEntity e : module.getSignature()) {
            if (!e.isBuiltIn()) {
                axioms.add(df.getOWLDeclarationAxiom(e));
            }
        }
        Collections.sort(axioms, Comparator.comparing(Object::toString));
        List<OWLAxiom> logical = new ArrayList<>(module.getLogicalAxioms());
        Collections.sort(logical, Comparator.comparing(Object::toString));
        axioms.addAll(logical);
        try (OutputStream o = new FileOutputStream(out)) {
            write(module, axioms, o);
        }
        try (PrintWriter w = writer(new File(out.getPath() + ".count"))) {
            w.println(module.getLogicalAxiomCount());
        }
    }
}
