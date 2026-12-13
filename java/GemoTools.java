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
import java.nio.file.StandardCopyOption;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.functional.renderer.FunctionalSyntaxObjectRenderer;
import org.semanticweb.owlapi.model.AxiomType;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLAnnotation;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLDataIntersectionOf;
import org.semanticweb.owlapi.model.OWLDataUnionOf;
import org.semanticweb.owlapi.model.OWLDeclarationAxiom;
import org.semanticweb.owlapi.model.OWLDifferentIndividualsAxiom;
import org.semanticweb.owlapi.model.OWLDisjointClassesAxiom;
import org.semanticweb.owlapi.model.OWLDisjointDataPropertiesAxiom;
import org.semanticweb.owlapi.model.OWLDisjointObjectPropertiesAxiom;
import org.semanticweb.owlapi.model.OWLDisjointUnionAxiom;
import org.semanticweb.owlapi.model.OWLClassExpression;
import org.semanticweb.owlapi.model.OWLEquivalentClassesAxiom;
import org.semanticweb.owlapi.model.OWLEquivalentDataPropertiesAxiom;
import org.semanticweb.owlapi.model.OWLEquivalentObjectPropertiesAxiom;
import org.semanticweb.owlapi.model.OWLLogicalAxiom;
import org.semanticweb.owlapi.model.OWLObject;
import org.semanticweb.owlapi.model.OWLObjectIntersectionOf;
import org.semanticweb.owlapi.model.OWLObjectUnionOf;
import org.semanticweb.owlapi.model.OWLSameIndividualAxiom;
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
 * java -cp Ont2clauses.jar:gemo-tools.jar GemoTools snapshot ONTOLOGY SIGNATURE OUT_DIR [check]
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
 * <li>documents.txt (written first, as soon as the input is read): "F TAB hex(local path)" for
 * every document of the imports closure that is a local file, "U TAB hex(document IRI)" for a
 * document that may be a local file whose path is not known (see {@link #localFile}).</li>
 * <li>inexact.txt (with check; needed by write-module): the snapshot read back as GeMo reads it: "I TAB hex(axiom)" for a logical axiom
 * that is not exactly a logical axiom of the input, "L TAB hex(axiom)" for a logical axiom of the
 * input that it lost (normally empty, see {@link Renderer}).</li>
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
 * java -cp Ont2clauses.jar:gemo-tools.jar GemoTools write-module SNAPSHOT SPLIT_DIR INDICES MAP OUT
 * </pre>
 *
 * Writes the deductive module: the axioms SPLIT_DIR/axiom_i.owl for the indices i listed in the
 * file INDICES (one per line), each checked to be an axiom of SNAPSHOT (read once, anonymous
 * individuals keep their IDs) that is exactly an axiom of the input (inexact.txt), and the
 * declaration axioms of SNAPSHOT for their entities, with the renamings of the snapshot (file
 * MAP, as written by snapshot) undone on the OWL objects, to OUT (OWL functional syntax), and the
 * number of its logical axioms to OUT.count.
 */
public class GemoTools {

    public static void main(String[] args) throws Exception {
        if ((args.length == 4 || args.length == 5 && args[4].equals("check")) && args[0].equals("snapshot")) {
            snapshot(new File(args[1]), new File(args[2]), new File(args[3]), args.length == 5);
        } else if (args.length == 3 && args[0].equals("split-normalise")) {
            splitNormalise(new File(args[1]), new File(args[2]));
        } else if (args.length == 6 && args[0].equals("write-module")) {
            writeModule(new File(args[1]), new File(args[2]), new File(args[3]), new File(args[4]), new File(args[5]));
        } else {
            System.err.println("usage: GemoTools snapshot ONTOLOGY SIGNATURE OUT_DIR [check]"
                    + " | split-normalise ONTOLOGY OUT_DIR | write-module SNAPSHOT SPLIT_DIR INDICES MAP OUT");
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
     * {@link Renderer}. (saveOntology adds comments "# Class: IRI" whose IRI is not escaped: an IRI
     * with a line break makes the rest of the comment OWL text.)
     */
    static void write(OWLOntology ont, java.util.Collection<OWLAxiom> axioms, OutputStream out) throws Exception {
        DefaultPrefixManager prefixes = new SafePrefixes();
        Writer w = new BufferedWriter(new OutputStreamWriter(out, StandardCharsets.UTF_8));
        for (Map.Entry<String, String> p : new java.util.TreeMap<>(prefixes.getPrefixName2PrefixMap()).entrySet()) {
            w.write("Prefix(" + p.getKey() + "=<" + p.getValue() + ">)\n");
        }
        w.write("\nOntology(\n");
        Renderer renderer = new Renderer(ont, w);
        renderer.setPrefixManager(prefixes);
        for (OWLAxiom ax : axioms) {
            ax.accept(renderer);
            w.write("\n");
        }
        w.write(")\n");
        w.flush();
    }

    /**
     * The standard prefixes (owl:, rdf:, rdfs:, xml:, xsd:), used only for an IRI whose rest is a
     * plain local name: the OWL API abbreviates without checking that the rest can be read back
     * as one (owl:a. would not parse); every other IRI is written in full.
     */
    static class SafePrefixes extends DefaultPrefixManager {
        static final Pattern LOCAL = Pattern.compile("[A-Za-z_][A-Za-z0-9_\\-]*");

        @Override
        public String getPrefixIRI(IRI iri) {
            String p = super.getPrefixIRI(iri);
            return p != null && LOCAL.matcher(p.substring(p.indexOf(':') + 1)).matches() ? p : null;
        }
    }

    /**
     * The OWL API's functional-syntax renderer, except for objects with a single operand. The
     * parser collects operands into a set, so ObjectIntersectionOf(B B) is read as an intersection
     * with the one operand B, and EquivalentClasses(A A) as an axiom with the one operand A; the
     * OWL API renderer writes the former as B and drops the latter altogether, so reading what it
     * wrote gives another object (and DisjointUnion(A B) for a disjoint union with one operand,
     * which does not parse). Here they are written with the operand twice, which is read back as
     * the same object (every snapshot is checked for this, see {@link #snapshot}). Prefixed names:
     * see {@link SafePrefixes}.
     */
    static class Renderer extends FunctionalSyntaxObjectRenderer {
        final Writer w;

        Renderer(OWLOntology ont, Writer w) {
            super(ont, w);
            this.w = w;
        }

        /** NAME( annotations operand operand ), the axiom or expression x with one operand. */
        private boolean twice(String name, OWLObject x, List<? extends OWLObject> operands) {
            if (operands.size() != 1) {
                return false;
            }
            try {
                w.write(name + "(");
                if (x instanceof OWLAxiom) {
                    for (OWLAnnotation a : ((OWLAxiom) x).annotationsAsList()) {
                        a.accept(this);
                        w.write(" ");
                    }
                }
                operands.get(0).accept(this);
                w.write(" ");
                operands.get(0).accept(this);
                w.write(")");
            } catch (java.io.IOException e) {
                throw new java.io.UncheckedIOException(e);
            }
            return true;
        }

        @Override public void visit(OWLObjectIntersectionOf x) {
            if (!twice("ObjectIntersectionOf", x, x.getOperandsAsList())) super.visit(x);
        }
        @Override public void visit(OWLObjectUnionOf x) {
            if (!twice("ObjectUnionOf", x, x.getOperandsAsList())) super.visit(x);
        }
        @Override public void visit(OWLDataIntersectionOf x) {
            if (!twice("DataIntersectionOf", x, x.getOperandsAsList())) super.visit(x);
        }
        @Override public void visit(OWLDataUnionOf x) {
            if (!twice("DataUnionOf", x, x.getOperandsAsList())) super.visit(x);
        }
        @Override public void visit(OWLEquivalentClassesAxiom x) {
            if (!twice("EquivalentClasses", x, x.getOperandsAsList())) super.visit(x);
        }
        @Override public void visit(OWLDisjointClassesAxiom x) {
            if (!twice("DisjointClasses", x, x.getOperandsAsList())) super.visit(x);
        }
        @Override public void visit(OWLEquivalentObjectPropertiesAxiom x) {
            if (!twice("EquivalentObjectProperties", x, x.getOperandsAsList())) super.visit(x);
        }
        @Override public void visit(OWLDisjointObjectPropertiesAxiom x) {
            if (!twice("DisjointObjectProperties", x, x.getOperandsAsList())) super.visit(x);
        }
        @Override public void visit(OWLEquivalentDataPropertiesAxiom x) {
            if (!twice("EquivalentDataProperties", x, x.getOperandsAsList())) super.visit(x);
        }
        @Override public void visit(OWLDisjointDataPropertiesAxiom x) {
            if (!twice("DisjointDataProperties", x, x.getOperandsAsList())) super.visit(x);
        }
        @Override public void visit(OWLDisjointUnionAxiom x) {
            // DisjointUnion(A {B}): the OWL API writes DisjointUnion(A B), which does not parse
            List<OWLClassExpression> operands = x.getOperandsAsList();
            if (operands.size() != 1) {
                super.visit(x);
                return;
            }
            try {
                w.write("DisjointUnion(");
                for (OWLAnnotation a : x.annotationsAsList()) {
                    a.accept(this);
                    w.write(" ");
                }
                x.getOWLClass().accept(this);
                w.write(" ");
                operands.get(0).accept(this);
                w.write(" ");
                operands.get(0).accept(this);
                w.write(")");
            } catch (java.io.IOException e) {
                throw new java.io.UncheckedIOException(e);
            }
        }
        @Override public void visit(OWLSameIndividualAxiom x) {
            if (!twice("SameIndividual", x, x.getOperandsAsList())) super.visit(x);
        }
        @Override public void visit(OWLDifferentIndividualsAxiom x) {
            if (!twice("DifferentIndividuals", x, x.getOperandsAsList())) super.visit(x);
        }
    }

    /**
     * A manager that keeps the node IDs of anonymous individuals as they are written. GeMo reads
     * its own files (the snapshot and the pieces of it) with it, so that an anonymous individual
     * is the same object in each of them; the snapshot itself was written from the input as the
     * OWL API read it (with the IDs renamed apart per document, so that equal IDs in different
     * documents of the imports closure stay different individuals).
     */
    static OWLOntologyManager keepingIds() {
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        man.getOntologyConfigurator().withRemapAllAnonymousIndividualsIds(false);
        return man;
    }

    static PrintWriter writer(File f) throws Exception {
        return new PrintWriter(f, StandardCharsets.UTF_8.name());
    }

    // ------------------------------------------------------------------ snapshot

    /**
     * The local file of an ontology document, as the OWL API reads it (through java.net.URL):
     * file URLs without a host or with the host localhost or ~ (see the JDK's file URL handler,
     * which decodes the path), and the jar file of a jar: URL. null: not a local file (http, ...).
     * IllegalArgumentException: a document that may be a local file whose path is not known (a
     * file URL with another host, which is a network path on some systems, or a malformed URL).
     */
    static File localFile(IRI doc) {
        String scheme = doc.getScheme();
        if (scheme == null) {
            throw new IllegalArgumentException("no scheme");
        }
        if (scheme.equalsIgnoreCase("jar")) {
            String s = doc.toString();
            int bang = s.lastIndexOf("!/");
            if (bang < 0) {
                throw new IllegalArgumentException("jar URL without !/");
            }
            return localFile(IRI.create(s.substring(4, bang)));
        }
        if (!scheme.equalsIgnoreCase("file")) {
            return null;
        }
        java.net.URI uri = doc.toURI();   // IllegalArgumentException if malformed
        String host = uri.getHost() != null ? uri.getHost() : uri.getRawAuthority();
        if (host != null && !host.isEmpty() && !host.equalsIgnoreCase("localhost") && !host.equals("~")) {
            throw new IllegalArgumentException("file URL with the host " + host);
        }
        if (uri.getPath() == null || uri.getPath().isEmpty()) {
            throw new IllegalArgumentException("file URL without a path");
        }
        try {   // the path alone (no host, query or fragment), as a file (File(URI) decodes it)
            return new File(new java.net.URI("file", null, uri.getPath(), null)).getAbsoluteFile();
        } catch (java.net.URISyntaxException e) {
            throw new IllegalArgumentException(e);
        }
    }

    static void snapshot(File ontology, File signature, File outDir, boolean check) throws Exception {
        outDir.mkdirs();
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        OWLOntology ont = man.loadOntologyFromOntologyDocument(ontology);

        // the documents of the imports closure, at once (GeMo reads this file even if the run is
        // stopped later): "F TAB hex(path)" for a local file, "U TAB hex(document IRI)" for a
        // document that may be a local file whose path is not known
        File documents = new File(outDir, "documents.txt");
        File partial = new File(outDir, "documents.tmp");
        try (PrintWriter w = writer(partial)) {
            for (OWLOntology o : ont.getImportsClosure()) {
                IRI doc = man.getOntologyDocumentIRI(o);
                if (doc == null) {
                    continue;
                }
                try {
                    File f = localFile(doc);
                    if (f != null) {
                        w.println("F\t" + hex(f.getPath()));
                    }
                } catch (IllegalArgumentException e) {
                    w.println("U\t" + hex(doc.toString()));
                }
            }
        }
        Files.move(partial.toPath(), documents.toPath(), StandardCopyOption.ATOMIC_MOVE,
                StandardCopyOption.REPLACE_EXISTING);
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
        for (OWLOntology o : new ArrayList<>(ont.getImportsClosure())) {
            man.removeOntology(o);
        }
        ont = null;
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
        StringBuilder mapping = new StringBuilder();
        if (unsafe.isEmpty()) {
            try (OutputStream o = new FileOutputStream(out)) {
                text.writeTo(o);
            }
            text = null;
        } else {
            // aliases: a prefix that occurs nowhere in the input (any IRI, literal or annotation
            // of the closure, as serialised, and the signature file), so no alias equals an IRI of
            // the input or a name of the signature
            String all = text.toString(StandardCharsets.UTF_8.name());
            text = null;
            String sig = signature.isFile() ? new String(Files.readAllBytes(signature.toPath()), StandardCharsets.UTF_8) : "";
            String prefix = freshPrefix(all, sig);
            all = null;

            Collections.sort(unsafe, Comparator.comparing((OWLEntity e) -> e.isOWLClass() ? 0 : 1)
                    .thenComparing(e -> e.getIRI().toString()));
            Map<OWLEntity, IRI> renaming = new HashMap<>();
            int next = 1;
            for (OWLEntity e : unsafe) {
                IRI fresh = IRI.create(prefix + (next++));
                renaming.put(e, fresh);
                mapping.append(e.isOWLClass() ? 'C' : 'R').append('\t').append(fresh).append('\t')
                        .append(hex(e.getIRI().toString())).append('\n');
            }
            // the renamer copies every changed axiom with an OWLObjectDuplicator, which gives
            // anonymous individuals new IDs unless the manager keeps them: without this, an
            // individual shared by a renamed and an unrenamed axiom (or declaration) would be
            // split into two in the snapshot and in dm (the IDs were already made distinct per
            // document when the closure was loaded)
            man.getOntologyConfigurator().withRemapAllAnonymousIndividualsIds(false);
            OWLEntityRenamer renamer = new OWLEntityRenamer(man, Collections.singleton(flat));
            man.applyChanges(renamer.changeIRI(renaming));
            try (OutputStream o = new FileOutputStream(out)) {
                write(flat, flat.getAxioms(), o);
            }
            System.err.println("renamed " + unsafe.size() + " name(s) that the clause format cannot represent");
        }
        try (PrintWriter w = writer(mapFile)) {
            w.print(mapping);
        }

        // the snapshot read back as GeMo reads it (split-normalise, write-module): its logical
        // axioms that are not exactly logical axioms of the input ("I", dm must not contain them)
        // and the logical axioms of the input it lost ("L"), as hex(toString)
        if (!check) {
            return;
        }
        Set<OWLLogicalAxiom> written = flat.getLogicalAxioms();
        OWLOntologyManager reader = keepingIds();
        Set<OWLLogicalAxiom> read = reader.loadOntologyFromOntologyDocument(out).getLogicalAxioms();
        try (PrintWriter w = writer(new File(outDir, "inexact.txt"))) {
            for (OWLLogicalAxiom ax : read) {
                if (!written.contains(ax)) {
                    w.println("I\t" + hex(ax.toString()));
                }
            }
            for (OWLLogicalAxiom ax : written) {
                if (!read.contains(ax)) {
                    w.println("L\t" + hex(ax.toString()));
                }
            }
        }
    }

    /**
     * The first of urn:gemo:escaped:, urn:gemo:escaped-2:, urn:gemo:escaped-3:, ... that occurs in
     * none of the texts; one scan of each text collects the occupied ones.
     */
    static String freshPrefix(String... texts) {
        Set<String> taken = new HashSet<>();
        Pattern p = Pattern.compile("urn:gemo:escaped(?:-([0-9]+))?:");
        for (String t : texts) {
            Matcher m = p.matcher(t);
            while (m.find()) {
                taken.add(m.group(1) == null ? "" : m.group(1));
            }
        }
        if (!taken.contains("")) {
            return "urn:gemo:escaped:";
        }
        int k = 2;
        while (taken.contains(String.valueOf(k))) {
            k++;
        }
        return "urn:gemo:escaped-" + k + ":";
    }

    // ------------------------------------------------------------------ split-normalise

    static void splitNormalise(File ontology, File outDir) throws Exception {
        outDir.mkdirs();
        OWLOntologyManager man = keepingIds();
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

    static void writeModule(File snapshot, File splitDir, File indices, File mapFile, File out) throws Exception {
        // the axioms are taken from one reading of the snapshot (anonymous individuals keep their
        // IDs: an individual shared by axioms of O is shared by their copies in dm)
        OWLOntologyManager man = keepingIds();
        OWLDataFactory df = man.getOWLDataFactory();
        OWLOntology snap = man.loadOntologyFromOntologyDocument(snapshot);
        Set<String> inexact = new HashSet<>();
        File inexactFile = new File(snapshot.getParentFile(), "inexact.txt");
        for (String line : Files.readAllLines(inexactFile.toPath(), StandardCharsets.UTF_8)) {
            if (line.startsWith("I\t")) {
                inexact.add(unhex(line.substring(2)));
            }
        }
        OWLOntology module = man.createOntology();
        for (String line : Files.readAllLines(indices.toPath(), StandardCharsets.UTF_8)) {
            if (line.trim().isEmpty()) {
                continue;
            }
            File f = new File(splitDir, "axiom_" + Integer.parseInt(line.trim()) + ".owl");
            OWLOntology single = man.loadOntologyFromOntologyDocument(f);
            for (OWLAxiom ax : single.getLogicalAxioms()) {
                if (!snap.containsAxiom(ax)) {
                    throw new IllegalStateException("deductive module: not an axiom of the snapshot: " + ax);
                }
                if (inexact.contains(ax.toString())) {
                    throw new IllegalStateException("deductive module: the axiom " + ax
                            + " is not exactly an axiom of the input (OWL functional syntax cannot reproduce it)");
                }
                man.addAxiom(module, ax);
            }
            man.removeOntology(single);
        }
        // no declarations of its own: those of O (exactly, with their annotations) for the
        // entities of the module
        Set<OWLEntity> entities = module.getSignature();
        List<OWLAxiom> declarations = new ArrayList<>();
        for (OWLDeclarationAxiom d : snap.getAxioms(AxiomType.DECLARATION)) {
            if (entities.contains(d.getEntity())) {
                declarations.add(d);
            }
        }
        man.addAxioms(module, declarations);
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
        List<OWLAxiom> axioms = new ArrayList<>(module.getAxioms(AxiomType.DECLARATION));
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
