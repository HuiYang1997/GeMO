import java.io.BufferedWriter;
import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.FileOutputStream;
import java.io.OutputStream;
import java.io.OutputStreamWriter;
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
import org.semanticweb.owlapi.model.OWLLiteral;
import org.semanticweb.owlapi.model.OWLLogicalAxiom;
import org.semanticweb.owlapi.model.OWLObject;
import org.semanticweb.owlapi.model.OWLObjectAllValuesFrom;
import org.semanticweb.owlapi.model.OWLObjectComplementOf;
import org.semanticweb.owlapi.model.OWLObjectIntersectionOf;
import org.semanticweb.owlapi.model.OWLObjectSomeValuesFrom;
import org.semanticweb.owlapi.model.OWLObjectUnionOf;
import org.semanticweb.owlapi.model.OWLQuantifiedObjectRestriction;
import org.semanticweb.owlapi.model.OWLSameIndividualAxiom;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLEntity;
import org.semanticweb.owlapi.model.OWLObjectProperty;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;
import org.semanticweb.owlapi.model.parameters.Imports;
import org.semanticweb.owlapi.util.DefaultPrefixManager;
import org.semanticweb.owlapi.util.OWLObjectDuplicator;
import org.semanticweb.owlapi.vocab.OWL2Datatype;

/**
 * OWL API helper of GeMo (compiled against gemo/jars/Ont2clauses.jar, which bundles OWL API 5
 * and the normaliser). Strings that may contain arbitrary characters (IRIs, paths) are written
 * as hex-encoded UTF-8, so that the files can be read line by line; every path argument is given
 * the same way (see {@link #pathArg}).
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
 * <li>documents.txt (written first, as soon as the input is read): "R TAB dev TAB inode" of the
 * ontology file read, "F TAB hex(local path) [TAB dev TAB inode]" for every document of the
 * imports closure that is a local file, "U TAB hex(document IRI)" for a document that may be a
 * local file whose path is not known (see {@link #localFile}), and last "E TAB number of the
 * lines before" (without it the list is incomplete).</li>
 * <li>inexact.txt (with check; needed by write-module): the snapshot read back as GeMo reads it,
 * with the renamings undone, against the axioms of the input as read: "I TAB hex(axiom as read
 * back)" for an axiom of any kind that is not exactly an axiom of the input, "L TAB hex(axiom)"
 * for an axiom of the input that it lost (normally empty, see {@link Renderer}). If the logical
 * content of the logical axioms differs, the snapshot fails.</li>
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
 * declaration axioms of SNAPSHOT (exactly axioms of the input) for their entities and for the
 * entities of these declarations, with the renamings of the snapshot (file MAP, as written by
 * snapshot) undone on the OWL objects, to OUT (OWL functional syntax), and the number of its
 * logical axioms to OUT.count.
 */
public class GemoTools extends GemoPaths {

    /**
     * Run with locality-module.jar (its own OWL API), without Ont2clauses.jar.
     * Invoke the very same public main on each request. The caller rewrites the
     * signature and removes the old output before sending a byte, and reads the
     * module only after main returns. Thus neither the signatures nor the
     * modules are combined, and the same edges and proofs feed gm, gm* and dm.
     */
    public static class Locality extends GemoPaths {
        public static void main(String[] args) throws Exception {
            // Look it up at runtime so GemoTools still builds against Ont2clauses.jar alone.
            java.lang.reflect.Method extract = Class.forName("org.semanticweb.HermiT.examples.LocalityModule")
                    .getMethod("main", String[].class);
            for (int i = 1; i < args.length; i += 2) args[i] = pathArg(args[i]).getPath();
            while (System.in.read() != -1) {
                extract.invoke(null, (Object) args);
                System.out.println("GEMO_LOCALITY_DONE");
                System.out.flush();
            }
        }
    }

    public static void main(String[] args) throws Exception {
        try {
            run(args);
        } catch (StackOverflowError e) {
            System.err.println("Ontology nested too deeply for the bundled OWL API (" + args[0] + ")");
            System.exit(1);
        }
    }

    static void run(String[] args) throws Exception {
        if ((args.length == 4 || args.length == 5 && args[4].equals("check")) && args[0].equals("snapshot")) {
            snapshot(pathArg(args[1]), pathArg(args[2]), pathArg(args[3]), args.length == 5);
        } else if (args.length == 3 && args[0].equals("split-normalise")) {
            splitNormalise(pathArg(args[1]), pathArg(args[2]));
        } else if (args.length == 6 && args[0].equals("write-module")) {
            writeModule(pathArg(args[1]), pathArg(args[2]), pathArg(args[3]), pathArg(args[4]), pathArg(args[5]));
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
     * The axioms in a fixed order (by their OWL API rendering). The OWL API's axiom sets iterate in
     * an order that varies between JVM runs; the snapshot's order fixes the clause numbering of the
     * normaliser and so the tie-break between equally cheap proofs of dm, which made dm differ
     * between runs on the same input.
     */
    static List<OWLAxiom> sorted(java.util.Collection<OWLAxiom> axioms) {
        List<OWLAxiom> list = new ArrayList<>(axioms);
        Collections.sort(list, Comparator.comparing(Object::toString));
        return list;
    }

    /**
     * The standard prefixes (owl:, rdf:, rdfs:, xml:, xsd:), used only for an IRI that is exactly
     * the prefix's IRI followed by a plain local name; every other IRI is written in full. The OWL
     * API abbreviates whenever the IRI starts with a prefix's IRI and ends with a local name, and
     * writes the prefix and that local name only, dropping what lies between (xml: is
     * http://www.w3.org/XML/1998/namespace, without a separator: ...namespaceX:B and
     * ...namespaceB were both written xml:B, one class for two); and it does not check that the
     * result can be read back as one name (owl:a. would not parse).
     */
    static class SafePrefixes extends DefaultPrefixManager {
        static final long serialVersionUID = 1L;
        static final Pattern LOCAL = Pattern.compile("[A-Za-z_][A-Za-z0-9_\\-]*");

        @Override
        public String getPrefixIRI(IRI iri) {
            String p = super.getPrefixIRI(iri);
            if (p == null) {
                return null;
            }
            int colon = p.indexOf(':');
            String namespace = getPrefix(p.substring(0, colon + 1));
            String local = p.substring(colon + 1);
            return namespace != null && LOCAL.matcher(local).matches() && (namespace + local).equals(iri.toString())
                    ? p : null;
        }
    }

    /**
     * The OWL API's functional-syntax renderer, except for objects with a single operand. The
     * parser collects operands into a set, so ObjectIntersectionOf(B B) is read as an intersection
     * with the one operand B, and EquivalentClasses(A A) as an axiom with the one operand A; the
     * OWL API renderer writes the former as B and drops the latter altogether, so reading what it
     * wrote gives another object (and DisjointUnion(A B) for a disjoint union with one operand,
     * which does not parse). Here they are written with the operand twice, which is read back as
     * the same object (every snapshot is checked for this, see {@link #snapshot}). Literals with a
     * language tag that the parser would not read back (see {@link #visit(OWLLiteral)}) are written
     * in the typed form rdf:PlainLiteral that produced them.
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

        /**
         * Whether a language tag is read back as itself: lower-case letters and digits in
         * non-empty subtags separated by single '-', i.e. [a-z0-9]+(-[a-z0-9]+)*, checked by one
         * scan (a regular expression with a repeated group recurses once per subtag in
         * java.util.regex and overflows the stack on long tags).
         */
        static boolean readsBack(String lang) {
            boolean subtag = false;   // inside a subtag (after at least one character of it)
            for (int i = 0; i < lang.length(); i++) {
                char c = lang.charAt(i);
                if ((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9')) {
                    subtag = true;
                } else if (c == '-' && subtag) {
                    subtag = false;
                } else {
                    return false;
                }
            }
            return subtag;
        }

        /**
         * A literal "lex"@lang is read with the language tag in lower case, and "lex"^^rdf:langString
         * (no tag) as "lex"; but the OWL API reads "text@TAG"^^rdf:PlainLiteral as the literal with
         * the lexical form text (up to the last @) and the tag TAG as written, possibly empty or
         * with capitals. Such a literal is written in that form again, which reads back as itself.
         */
        @Override public void visit(OWLLiteral lit) {
            if (!lit.getDatatype().getIRI().equals(OWL2Datatype.RDF_LANG_STRING.getIRI())
                    || readsBack(lit.getLang())) {
                super.visit(lit);
                return;
            }
            String text = lit.getLiteral() + "@" + lit.getLang();
            try {
                w.write("\"" + text.replace("\\", "\\\\").replace("\"", "\\\"") + "\"^^<"
                        + OWL2Datatype.RDF_PLAIN_LITERAL.getIRI() + ">");
            } catch (java.io.IOException e) {
                throw new java.io.UncheckedIOException(e);
            }
        }

        // Same functional syntax in operand order, with a singleton junction's
        // operand repeated as in twice(). Keep the pending operands and closing
        // parentheses on the heap instead of recursing through accept/visit.
        private void expression(OWLObject root) {
            java.util.Deque<Object> stack = new java.util.ArrayDeque<>();
            stack.push(root);
            try {
                while (!stack.isEmpty()) {
                    Object x = stack.pop();
                    if (x instanceof String) {
                        w.write((String) x);
                    } else if (x instanceof OWLObjectSomeValuesFrom || x instanceof OWLObjectAllValuesFrom) {
                        OWLQuantifiedObjectRestriction q = (OWLQuantifiedObjectRestriction) x;
                        w.write(q.getClassExpressionType().getName() + "(");
                        q.getProperty().accept(this);
                        w.write(" ");
                        stack.push(")");
                        stack.push(q.getFiller());
                    } else if (x instanceof OWLObjectComplementOf) {
                        w.write("ObjectComplementOf(");
                        stack.push(")");
                        stack.push(((OWLObjectComplementOf) x).getOperand());
                    } else if (x instanceof OWLObjectIntersectionOf || x instanceof OWLObjectUnionOf
                            || x instanceof OWLDataIntersectionOf || x instanceof OWLDataUnionOf) {
                        String name = x instanceof OWLClassExpression
                                ? ((OWLClassExpression) x).getClassExpressionType().getName()
                                : x instanceof OWLDataIntersectionOf ? "DataIntersectionOf" : "DataUnionOf";
                        w.write(name + "(");
                        List<?> args = ((org.semanticweb.owlapi.model.HasOperands<?>) x).getOperandsAsList();
                        stack.push(")");
                        if (args.size() == 1) {
                            stack.push(args.get(0));
                            stack.push(" ");
                        }
                        for (int i = args.size() - 1; i >= 0; i--) {
                            stack.push(args.get(i));
                            if (i > 0) stack.push(" ");
                        }
                    } else {
                        ((OWLObject) x).accept(this);
                    }
                }
            } catch (java.io.IOException e) {
                throw new java.io.UncheckedIOException(e);
            }
        }

        @Override public void visit(OWLObjectSomeValuesFrom x) { expression(x); }
        @Override public void visit(OWLObjectAllValuesFrom x) { expression(x); }
        @Override public void visit(OWLObjectComplementOf x) { expression(x); }
        @Override public void visit(OWLObjectIntersectionOf x) { expression(x); }
        @Override public void visit(OWLObjectUnionOf x) { expression(x); }
        @Override public void visit(OWLDataIntersectionOf x) { expression(x); }
        @Override public void visit(OWLDataUnionOf x) { expression(x); }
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

    /**
     * Text lines written to a file; unlike PrintWriter, every write or close error is an
     * IOException (a file that GeMo reads must not be published empty or truncated).
     */
    static class Lines implements AutoCloseable {
        final Writer w;

        Lines(File f) throws java.io.IOException {
            w = new BufferedWriter(new OutputStreamWriter(new FileOutputStream(f), StandardCharsets.UTF_8));
        }

        void println(Object line) throws java.io.IOException {
            w.write(line + "\n");
        }

        @Override
        public void close() throws java.io.IOException {
            w.close();
        }
    }

    /** "dev TAB inode" of an existing file (following symbolic links), null if not available. */
    static String identity(File f) {
        try {
            Map<String, Object> a = Files.readAttributes(f.toPath(), "unix:dev,ino");
            return a.get("dev") + "\t" + a.get("ino");
        } catch (Exception e) {   // no unix view (Windows), ...
            return null;
        }
    }

    // ------------------------------------------------------------------ snapshot

    /**
     * The local file of an ontology document, as the OWL API reads it (through java.net.URL):
     * file URLs without a host or with the host localhost or ~ (the JDK's file URL handler opens
     * the decoded path, without query or fragment), and the archive of a jar: URL whose archive
     * URL (up to the first !/) is such a file URL (the JDK's jar loader, URLJarFile, opens the
     * decoded URL.getFile() of the archive URL: path and query, e.g. the file "a.jar?x" for
     * jar:file:/a.jar?x!/o.owl). null: not a local file (http, ...).
     * IllegalArgumentException: a document that may be a local file whose path is not known (a
     * file URL with another host, which is a network path on some systems, or a malformed URL).
     */
    static File localFile(IRI doc) {
        String scheme = doc.getScheme();
        if (scheme == null) {
            throw new IllegalArgumentException("no scheme");
        }
        if (scheme.equalsIgnoreCase("jar")) {
            java.net.URL archive;
            try {
                java.net.URLConnection c = new java.net.URL(doc.toString()).openConnection();   // not connected yet
                archive = ((java.net.JarURLConnection) c).getJarFileURL();
            } catch (java.io.IOException | ClassCastException | IllegalArgumentException e) {
                throw new IllegalArgumentException("jar URL: " + e);
            }
            if (!archive.getProtocol().equalsIgnoreCase("file")) {   // downloaded by the JDK through its URL
                return localFile(IRI.create(archive.toString()));
            }
            String host = archive.getHost();
            if (host != null && !host.isEmpty() && !host.equalsIgnoreCase("localhost") && !host.equals("~")) {
                throw new IllegalArgumentException("jar URL of an archive with the host " + host);
            }
            if (archive.getFile().isEmpty()) {
                throw new IllegalArgumentException("jar URL without an archive path");
            }
            return new File(percentDecode(archive.getFile())).getAbsoluteFile();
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

    /**
     * The JDK's decoding of the path of a file URL (sun.net.www.ParseUtil.decode): every run of
     * %XX escapes is UTF-8, other characters stay as they are; IllegalArgumentException if
     * malformed (the JDK fails too, or reads another file).
     */
    static String percentDecode(String s) {
        if (s.indexOf('%') < 0) {
            return s;
        }
        StringBuilder out = new StringBuilder(s.length());
        int i = 0;
        while (i < s.length()) {
            if (s.charAt(i) != '%') {
                out.append(s.charAt(i++));
                continue;
            }
            ByteArrayOutputStream bytes = new ByteArrayOutputStream();
            while (i < s.length() && s.charAt(i) == '%') {
                if (i + 2 >= s.length()) {
                    throw new IllegalArgumentException("malformed escape in " + s);
                }
                int hi = Character.digit(s.charAt(i + 1), 16), lo = Character.digit(s.charAt(i + 2), 16);
                if (hi < 0 || lo < 0) {
                    throw new IllegalArgumentException("malformed escape in " + s);
                }
                bytes.write(hi * 16 + lo);
                i += 3;
            }
            try {
                out.append(StandardCharsets.UTF_8.newDecoder()
                        .onMalformedInput(java.nio.charset.CodingErrorAction.REPORT)
                        .onUnmappableCharacter(java.nio.charset.CodingErrorAction.REPORT)
                        .decode(java.nio.ByteBuffer.wrap(bytes.toByteArray())));
            } catch (java.nio.charset.CharacterCodingException e) {
                throw new IllegalArgumentException("malformed escape in " + s);
            }
        }
        return out.toString();
    }

    /**
     * Identity (see {@link #identity}) of the local file of a document now: NOT_LOCAL if it is
     * not a local file, UNKNOWN_PATH if it may be one whose path is not known, NO_IDENTITY if the
     * file has no identity (missing, or no unix view).
     */
    static String documentIdentity(IRI doc) {
        try {
            File f = localFile(doc);
            if (f == null) {
                return NOT_LOCAL;
            }
            String id = identity(f);
            return id == null ? NO_IDENTITY : id;
        } catch (IllegalArgumentException e) {
            return UNKNOWN_PATH;
        }
    }

    static final String NOT_LOCAL = "not local", UNKNOWN_PATH = "unknown path", NO_IDENTITY = "no identity";

    /**
     * The identities of the local files of the documents that the OWL API loads, taken when it
     * starts and when it finishes loading each one (a loader listener): {before, after} per
     * document IRI. If both are the same identity, that is the file read (it was replaced
     * neither before it was opened nor while it was read).
     */
    static final Map<IRI, String[]> LOADED = Collections.synchronizedMap(new HashMap<>());

    static void recordLoading(OWLOntologyManager man) {
        man.addOntologyLoaderListener(new org.semanticweb.owlapi.model.OWLOntologyLoaderListener() {
            static final long serialVersionUID = 1L;

            @Override
            public void startedLoadingOntology(LoadingStartedEvent e) {
                LOADED.put(e.getDocumentIRI(), new String[] {documentIdentity(e.getDocumentIRI()), null});
            }

            @Override
            public void finishedLoadingOntology(LoadingFinishedEvent e) {
                String[] ids = LOADED.get(e.getDocumentIRI());
                if (ids != null) {
                    ids[1] = documentIdentity(e.getDocumentIRI());
                }
            }
        });
    }

    /**
     * The targets of HTTP redirects to other protocols (file:, jar:, ...): the OWL API follows such
     * a redirect itself (by opening the Location URL), while the manager records the document
     * under its original http(s) IRI. Every http and https connection of the JVM goes through
     * {@link Redirects#install}, which records them here, with the identity of the target's local
     * file at the time of the redirect, i.e. before the OWL API opens it (see
     * {@link #documentIdentity}).
     */
    static final Map<IRI, String> REDIRECT_TARGETS = Collections.synchronizedMap(new java.util.LinkedHashMap<>());

    static class Redirects implements java.net.URLStreamHandlerFactory {
        final Map<String, java.net.URL> defaults = new HashMap<>();   // URLs with the JDK's handlers

        /** false: another factory is installed, the redirects cannot be recorded. */
        static boolean install() throws java.io.IOException {
            Redirects r = new Redirects();
            for (String p : new String[] {"http", "https"}) {
                r.defaults.put(p, new java.net.URL(p + "://localhost/"));
            }
            try {
                java.net.URL.setURLStreamHandlerFactory(r);
                return true;
            } catch (Error e) {
                return false;
            }
        }

        @Override
        public java.net.URLStreamHandler createURLStreamHandler(String protocol) {
            java.net.URL base = defaults.get(protocol.toLowerCase(java.util.Locale.ROOT));
            if (base == null) {
                return null;   // the JDK's handler
            }
            return new java.net.URLStreamHandler() {
                @Override
                protected java.net.URLConnection openConnection(java.net.URL u) throws java.io.IOException {
                    return wrap(new java.net.URL(base, u.toExternalForm()).openConnection());
                }

                @Override
                protected java.net.URLConnection openConnection(java.net.URL u, java.net.Proxy p) throws java.io.IOException {
                    return wrap(new java.net.URL(base, u.toExternalForm()).openConnection(p));
                }
            };
        }

        static java.net.URLConnection wrap(java.net.URLConnection c) {
            return c instanceof java.net.HttpURLConnection ? new Recording((java.net.HttpURLConnection) c) : c;
        }
    }

    /** An HTTP connection (of the JDK) that records the target of a redirect to another protocol. */
    static class Recording extends java.net.HttpURLConnection {
        final java.net.HttpURLConnection c;

        Recording(java.net.HttpURLConnection c) {
            super(c.getURL());
            this.c = c;
        }

        private void record() {
            try {
                int code = c.getResponseCode();
                String location = c.getHeaderField("Location");
                if (code >= 300 && code < 400 && location != null) {
                    java.net.URL target = new java.net.URL(c.getURL(), location);
                    String p = target.getProtocol().toLowerCase(java.util.Locale.ROOT);
                    if (!p.equals("http") && !p.equals("https")) {
                        IRI t = IRI.create(target.toString());
                        REDIRECT_TARGETS.putIfAbsent(t, documentIdentity(t));
                    }
                }
            } catch (java.io.IOException e) {
                // no response: nothing was redirected
            }
        }

        @Override public int getResponseCode() throws java.io.IOException { int r = c.getResponseCode(); record(); return r; }
        @Override public java.io.InputStream getInputStream() throws java.io.IOException { java.io.InputStream i = c.getInputStream(); record(); return i; }
        @Override public String getHeaderField(String name) { record(); return c.getHeaderField(name); }
        @Override public String getHeaderField(int n) { record(); return c.getHeaderField(n); }
        @Override public String getHeaderFieldKey(int n) { return c.getHeaderFieldKey(n); }
        @Override public Map<String, List<String>> getHeaderFields() { record(); return c.getHeaderFields(); }
        @Override public void connect() throws java.io.IOException { c.connect(); }
        @Override public void disconnect() { c.disconnect(); }
        @Override public boolean usingProxy() { return c.usingProxy(); }
        @Override public String getResponseMessage() throws java.io.IOException { return c.getResponseMessage(); }
        @Override public java.io.InputStream getErrorStream() { return c.getErrorStream(); }
        @Override public OutputStream getOutputStream() throws java.io.IOException { return c.getOutputStream(); }
        @Override public void setRequestMethod(String m) throws java.net.ProtocolException { c.setRequestMethod(m); }
        @Override public String getRequestMethod() { return c.getRequestMethod(); }
        @Override public void setInstanceFollowRedirects(boolean f) { c.setInstanceFollowRedirects(f); }
        @Override public boolean getInstanceFollowRedirects() { return c.getInstanceFollowRedirects(); }
        @Override public void setRequestProperty(String k, String v) { c.setRequestProperty(k, v); }
        @Override public void addRequestProperty(String k, String v) { c.addRequestProperty(k, v); }
        @Override public String getRequestProperty(String k) { return c.getRequestProperty(k); }
        @Override public Map<String, List<String>> getRequestProperties() { return c.getRequestProperties(); }
        @Override public void setConnectTimeout(int t) { c.setConnectTimeout(t); }
        @Override public int getConnectTimeout() { return c.getConnectTimeout(); }
        @Override public void setReadTimeout(int t) { c.setReadTimeout(t); }
        @Override public int getReadTimeout() { return c.getReadTimeout(); }
        @Override public void setDoInput(boolean b) { c.setDoInput(b); }
        @Override public boolean getDoInput() { return c.getDoInput(); }
        @Override public void setDoOutput(boolean b) { c.setDoOutput(b); }
        @Override public boolean getDoOutput() { return c.getDoOutput(); }
        @Override public void setUseCaches(boolean b) { c.setUseCaches(b); }
        @Override public boolean getUseCaches() { return c.getUseCaches(); }
        @Override public void setIfModifiedSince(long t) { c.setIfModifiedSince(t); }
        @Override public long getIfModifiedSince() { return c.getIfModifiedSince(); }
        @Override public void setAllowUserInteraction(boolean b) { c.setAllowUserInteraction(b); }
        @Override public boolean getAllowUserInteraction() { return c.getAllowUserInteraction(); }
        @Override public void setChunkedStreamingMode(int n) { c.setChunkedStreamingMode(n); }
        @Override public void setFixedLengthStreamingMode(int n) { c.setFixedLengthStreamingMode(n); }
        @Override public void setFixedLengthStreamingMode(long n) { c.setFixedLengthStreamingMode(n); }
        @Override public String getContentType() { return c.getContentType(); }
        @Override public String getContentEncoding() { return c.getContentEncoding(); }
        @Override public int getContentLength() { return c.getContentLength(); }
        @Override public long getContentLengthLong() { return c.getContentLengthLong(); }
        @Override public long getDate() { return c.getDate(); }
        @Override public long getExpiration() { return c.getExpiration(); }
        @Override public long getLastModified() { return c.getLastModified(); }
        @Override public long getHeaderFieldDate(String n, long d) { return c.getHeaderFieldDate(n, d); }
        @Override public int getHeaderFieldInt(String n, int d) { return c.getHeaderFieldInt(n, d); }
        @Override public long getHeaderFieldLong(String n, long d) { return c.getHeaderFieldLong(n, d); }
        @Override public java.security.Permission getPermission() throws java.io.IOException { return c.getPermission(); }
        @Override public Object getContent() throws java.io.IOException { return c.getContent(); }
        @Override public String toString() { return c.toString(); }
    }

    /**
     * A copy of the axioms with the entities of the map renamed, in one pass (each axiom is copied
     * once, whatever the number of its renamed entities: OWLEntityRenamer copies an axiom once per
     * renamed entity in it). Literals and anonymous individuals are kept as they are (the OWL
     * API's duplicator rebuilds literals from their lexical form and datatype, which changes
     * some, and gives anonymous individuals new IDs unless the manager keeps them).
     */
    static Map<OWLAxiom, OWLAxiom> renamed(OWLOntologyManager man, OWLOntology ont, Map<OWLEntity, IRI> map) {
        Map<OWLAxiom, OWLAxiom> copies = new HashMap<>();
        if (map.isEmpty()) {
            return copies;
        }
        man.getOntologyConfigurator().withRemapAllAnonymousIndividualsIds(false);
        OWLObjectDuplicator dup = new OWLObjectDuplicator(map, man) {
            @Override public OWLLiteral visit(OWLLiteral lit) {
                return lit;
            }
        };
        Set<OWLAxiom> affected = new HashSet<>();
        for (OWLEntity e : map.keySet()) {
            affected.addAll(ont.getReferencingAxioms(e));
        }
        for (OWLAxiom ax : affected) {
            OWLAxiom copy = dup.duplicateObject(ax);
            if (!copy.equals(ax)) {
                copies.put(ax, copy);
            }
        }
        return copies;
    }

    /** Renames the entities of the map in the ontology (see {@link #renamed}). */
    static void rename(OWLOntologyManager man, OWLOntology ont, Map<OWLEntity, IRI> map) {
        Map<OWLAxiom, OWLAxiom> copies = renamed(man, ont, map);
        man.removeAxioms(ont, copies.keySet());
        man.addAxioms(ont, copies.values());
    }

    /**
     * The renamings of a snapshot (file MAP): alias entity to original IRI, and inversely.
     */
    static Map<OWLEntity, IRI> readMap(OWLDataFactory df, File mapFile) throws java.io.IOException {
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
        return back;
    }

    static void snapshot(File ontology, File signature, File outDir, boolean check) throws Exception {
        outDir.mkdirs();
        boolean recording = Redirects.install();
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        recordLoading(man);
        // the root document read is the file GeMo checked (Python compares the identity "R"): the
        // same before and after reading it
        String before = identity(ontology);
        OWLOntology ont = man.loadOntologyFromOntologyDocument(ontology);
        String after = identity(ontology);
        if (before == null ? after != null : !before.equals(after)) {
            throw new IllegalStateException("the ontology file " + ontology + " was replaced while it was read");
        }

        // the documents of the imports closure, at once (GeMo reads this file even if the run is
        // stopped later): "R TAB dev TAB inode" of the root document as read (if known), "F TAB
        // hex(path) [TAB dev TAB inode]" for a local file, with the identity of the file that was
        // read (taken when the OWL API started and finished loading it, see recordLoading; the
        // same at both times, else the document was replaced while it was read: an error),
        // "U TAB hex(document IRI)" for a document that may be a local file whose path is not
        // known, and last "E TAB number of lines before" (a file without it is incomplete)
        File documents = new File(outDir, "documents.txt");
        File partial = new File(outDir, "documents.tmp");
        Map<IRI, String[]> docs = new java.util.LinkedHashMap<>();   // document IRI -> {before, after}
        for (OWLOntology o : ont.getImportsClosure()) {
            IRI doc = man.getOntologyDocumentIRI(o);
            if (doc != null) {
                String[] ids = LOADED.get(doc);
                // (not loaded through the manager's loader: its file is not known as read)
                docs.put(doc, ids != null ? ids.clone() : new String[] {NO_IDENTITY, NO_IDENTITY});
            }
        }
        synchronized (REDIRECT_TARGETS) {   // opened after the redirect, read by now
            for (Map.Entry<IRI, String> t : REDIRECT_TARGETS.entrySet()) {
                docs.putIfAbsent(t.getKey(), new String[] {t.getValue(), documentIdentity(t.getKey())});
            }
        }
        try (Lines w = new Lines(partial)) {
            int n = 0;
            if (before != null) {
                w.println("R\t" + before);
                n++;
            }
            for (Map.Entry<IRI, String[]> d : docs.entrySet()) {
                IRI doc = d.getKey();
                String scheme = String.valueOf(doc.getScheme()).toLowerCase(java.util.Locale.ROOT);
                if (!recording && (scheme.equals("http") || scheme.equals("https"))) {
                    w.println("U\t" + hex(doc.toString()));   // may have been redirected to a local file
                    n++;
                    continue;
                }
                File f;
                try {
                    f = localFile(doc);
                } catch (IllegalArgumentException e) {
                    w.println("U\t" + hex(doc.toString()));
                    n++;
                    continue;
                }
                if (f == null) {
                    continue;
                }
                String opened = d.getValue()[0], read = d.getValue()[1];
                if (!opened.equals(read)) {
                    throw new IllegalStateException("the document " + f + " of the imports closure was replaced while it was read");
                }
                boolean known = !opened.equals(NO_IDENTITY) && !opened.equals(NOT_LOCAL) && !opened.equals(UNKNOWN_PATH);
                // without an identity (no unix view, or no file there when it was read) GeMo
                // does not count the list as complete (unless it is the root document)
                w.println("F\t" + hex(f.getPath()) + (known ? "\t" + opened : ""));
                n++;
            }
            w.println("E\t" + n);
        }
        Files.move(partial.toPath(), documents.toPath(), StandardCopyOption.ATOMIC_MOVE,
                StandardCopyOption.REPLACE_EXISTING);
        try (Lines w = new Lines(new File(outDir, "signature.txt"))) {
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
        // the axioms of the input as the OWL API read them: the snapshot is checked against these
        Set<OWLAxiom> original = check ? new HashSet<>(flat.getAxioms()) : null;
        ByteArrayOutputStream text = new ByteArrayOutputStream();
        write(flat, sorted(flat.getAxioms()), text);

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
        Map<OWLEntity, IRI> back = new HashMap<>();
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
            OWLDataFactory df = man.getOWLDataFactory();
            int next = 1;
            for (OWLEntity e : unsafe) {
                IRI fresh = IRI.create(prefix + (next++));
                renaming.put(e, fresh);
                back.put(e.isOWLClass() ? df.getOWLClass(fresh) : df.getOWLObjectProperty(fresh), e.getIRI());
                mapping.append(e.isOWLClass() ? 'C' : 'R').append('\t').append(fresh).append('\t')
                        .append(hex(e.getIRI().toString())).append('\n');
            }
            rename(man, flat, renaming);
            try (OutputStream o = new FileOutputStream(out)) {
                write(flat, sorted(flat.getAxioms()), o);
            }
            System.err.println("renamed " + unsafe.size() + " name(s) that the clause format cannot represent");
        }
        try (Lines w = new Lines(mapFile)) {
            w.w.write(mapping.toString());
        }
        if (!check) {
            return;
        }

        // the snapshot read back as GeMo reads it (split-normalise, write-module), with the
        // renamings undone, against the axioms of the input as read: "I TAB hex(axiom as read
        // back)" for an axiom (of any kind) that is not exactly an axiom of the input (dm never
        // contains it), "L TAB hex(axiom)" for an axiom of the input that it lost. A logical
        // axiom whose logical content (without annotations) is lost or changed is an error: gm*
        // and dm would be computed from another ontology.
        OWLOntologyManager reader = keepingIds();
        OWLOntology read = reader.loadOntologyFromOntologyDocument(out);
        Map<OWLAxiom, OWLAxiom> undone = renamed(reader, read, back);
        Set<OWLAxiom> restored = new HashSet<>();
        try (Lines w = new Lines(new File(outDir, "inexact.txt"))) {
            for (OWLAxiom ax : read.getAxioms()) {
                OWLAxiom r = undone.getOrDefault(ax, ax);
                restored.add(r);
                if (!original.contains(r)) {
                    w.println("I\t" + hex(ax.toString()));
                }
            }
            for (OWLAxiom ax : original) {
                if (!restored.contains(ax)) {
                    w.println("L\t" + hex(ax.toString()));
                }
            }
        }
        Set<OWLAxiom> bodiesIn = new HashSet<>(), bodiesOut = new HashSet<>();
        for (OWLAxiom ax : original) {
            if (ax.isLogicalAxiom()) {
                bodiesIn.add(ax.getAxiomWithoutAnnotations());
            }
        }
        for (OWLAxiom ax : restored) {
            if (ax.isLogicalAxiom()) {
                bodiesOut.add(ax.getAxiomWithoutAnnotations());
            }
        }
        if (!bodiesIn.equals(bodiesOut)) {
            Set<OWLAxiom> lost = new HashSet<>(bodiesIn);
            lost.removeAll(bodiesOut);
            Set<OWLAxiom> added = new HashSet<>(bodiesOut);
            added.removeAll(bodiesIn);
            throw new IllegalStateException("OWL functional syntax does not reproduce the logical axioms of the input: lost "
                    + lost.size() + " " + first(lost) + ", changed or new " + added.size() + " " + first(added));
        }
    }

    static String first(Set<OWLAxiom> axioms) {
        return axioms.isEmpty() ? "" : "(e.g. " + axioms.iterator().next() + ")";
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
        try (Lines w = new Lines(new File(outDir, "count.txt"))) {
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
        // no declarations of its own: those of O (exactly, with their annotations, unless the
        // snapshot does not reproduce one exactly) for the entities of the module, and then for
        // the entities of these declarations (the annotation properties of their annotations, ...)
        Map<OWLEntity, List<OWLDeclarationAxiom>> declared = new HashMap<>();
        for (OWLDeclarationAxiom d : snap.getAxioms(AxiomType.DECLARATION)) {
            if (inexact.contains(d.toString())) {
                System.err.println("deductive module: the declaration " + d
                        + " is not exactly an axiom of the input; it is left out");
            } else {
                declared.computeIfAbsent(d.getEntity(), k -> new ArrayList<>()).add(d);
            }
        }
        Set<OWLEntity> seen = new HashSet<>(module.getSignature());
        java.util.ArrayDeque<OWLEntity> todo = new java.util.ArrayDeque<>(seen);
        List<OWLAxiom> declarations = new ArrayList<>();
        while (!todo.isEmpty()) {
            for (OWLDeclarationAxiom d : declared.getOrDefault(todo.poll(), Collections.emptyList())) {
                declarations.add(d);
                for (OWLEntity e : d.getSignature()) {
                    if (seen.add(e)) {
                        todo.add(e);
                    }
                }
            }
        }
        man.addAxioms(module, declarations);
        rename(man, module, readMap(df, mapFile));
        List<OWLAxiom> axioms = new ArrayList<>(module.getAxioms(AxiomType.DECLARATION));
        Collections.sort(axioms, Comparator.comparing(Object::toString));
        List<OWLAxiom> logical = new ArrayList<>(module.getLogicalAxioms());
        Collections.sort(logical, Comparator.comparing(Object::toString));
        axioms.addAll(logical);
        try (OutputStream o = new FileOutputStream(out)) {
            write(module, axioms, o);
        }
        try (Lines w = new Lines(new File(out.getPath() + ".count"))) {
            w.println(module.getLogicalAxiomCount());
        }
    }
}

// Both entry points check paths, without loading classes from the other version of the OWL API.
class GemoPaths {
    /**
     * A path argument: GeMo passes paths as hex-encoded bytes (UTF-8), because the JVM decodes
     * its command line with the platform encoding (sun.jnu.encoding) and replaces undecodable
     * bytes, so that a path given as such could name another file. The path is accepted only if
     * java.io.File will use exactly these bytes for it (it encodes names with that same platform
     * encoding).
     */
    static File pathArg(String hexBytes) {
        byte[] bytes = unhexBytes(hexBytes);
        String path;
        try {
            path = StandardCharsets.UTF_8.newDecoder().onMalformedInput(java.nio.charset.CodingErrorAction.REPORT)
                    .onUnmappableCharacter(java.nio.charset.CodingErrorAction.REPORT)
                    .decode(java.nio.ByteBuffer.wrap(bytes)).toString();
        } catch (java.nio.charset.CharacterCodingException e) {
            throw new IllegalArgumentException("the file name is not UTF-8: " + hexBytes);
        }
        if (!System.getProperty("os.name", "").startsWith("Windows")) {   // (Windows: UTF-16 names)
            java.nio.charset.Charset jnu;
            try {
                jnu = java.nio.charset.Charset.forName(System.getProperty("sun.jnu.encoding"));
            } catch (RuntimeException e) {
                jnu = null;
            }
            if (path.chars().anyMatch(c -> c >= 128) && (jnu == null || !jnu.newEncoder().canEncode(path)
                    || !java.util.Arrays.equals(path.getBytes(jnu), bytes))) {
                throw new IllegalArgumentException("Java cannot open the file " + path + " in this locale (file names are encoded in "
                        + System.getProperty("sun.jnu.encoding") + "); use a UTF-8 locale or rename the file");
            }
        }
        return new File(path);
    }

    static byte[] unhexBytes(String h) {
        byte[] b = new byte[h.length() / 2];
        for (int i = 0; i < b.length; i++) {
            b[i] = (byte) Integer.parseInt(h.substring(2 * i, 2 * i + 2), 16);
        }
        return b;
    }
}
