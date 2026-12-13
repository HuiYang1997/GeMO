"""Generate small random ALC ontologies (OWL functional syntax) and signatures.

Usage: python gen_random.py OUT_DIR N [SEED] [--short-names | --hard]

For every i < N writes OUT_DIR/case{i}.owl and OUT_DIR/case{i}.sig.  The
signature file uses the GeMo format: first line concept names, second line
role names, both separated by single spaces.

--hard generates inputs that exercise the I/O and rendering paths rather than the
algorithm alone (see hard_case): repeated operands (ObjectIntersectionOf(B B)),
annotations on axioms and declarations (nested ones, literals with LF, CR, CRLF, tab,
U+2028, quotes and backslashes, anonymous individuals shared between axioms),
annotation assertions, declarations, IRIs with spaces, parentheses, ", ",
constructor words such as "(and ", U+2028/U+2029/U+0085, names that look like
GeMo's clause syntax (_D1, Er._D1, Ar._D2, Eurn:r._D1), and imports (the imported
ontologies are written to OUT_DIR/imports/, which run_suite does not scan).
"""
import os
import pathlib
import random
import sys

NS = "http://example.org/gemo-test#"

# concept / role name templates of --hard ({k} = index); those with ASCII white space cannot
# be written in a signature file and are never in the signature
HARD_CONCEPTS = [
    NS + "C{k}",
    NS + "C{k}",
    "urn:x:B(and C{k}",
    "urn:x:B)or(C{k}",
    "urn:x:a, +Eurn:r._D5 C{k}",
    "urn:x:with space {k}",
    "_D{k}",
    "Er._D{k}",
    "Ar._D{k}",
    "Eurn:x:r{k}._D1",
    "urn:x:L\u2028S{k}",
    "urn:x:P\u2029{k}",
    "urn:x:N\u0085{k}",
    "urn:x:ObjectIntersectionOf(C{k}",
    "urn:x:-C{k}]",
]
HARD_ROLES = [
    NS + "r{k}",
    NS + "r{k}",
    "urn:x:r(and {k}",
    "urn:x:r, s{k}",
    "E{k}",
    "urn:x:R\u2028{k}",
    "Ar{k}._D1",
]
HARD_LITERALS = [
    "plain", "two\nlines", "crlf\r\nline", "cr\ronly", "tab\there", "ls\u2028ps\u2029nel\u0085",
    'quote " and backslash \\', "trailing newline\n", "(and ObjectIntersectionOf(<urn:x:A>))",
]
ASCII_WS = set(" \t\n\r\f\v")


def quoted(text):
    """A functional-syntax quoted string."""
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'


def hard_case(rng, out_dir, i):
    """One --hard case: the ontology text, the signature text and the imported ontologies."""
    n_c, n_r = rng.randint(3, 7), rng.randint(1, 3)
    concepts = list(dict.fromkeys(rng.choice(HARD_CONCEPTS).format(k=k) for k in range(n_c)))
    roles = list(dict.fromkeys(rng.choice(HARD_ROLES).format(k=k) for k in range(n_r)))
    iri = lambda x: f"<{x}>"
    blanks = [f"_:b{k}" for k in range(rng.randint(1, 2))]

    def concept(depth):
        x = rng.random()
        if depth <= 0 or x < 0.3:
            y = rng.random()
            if y < 0.05:
                return rng.choice(["owl:Thing", "owl:Nothing"])
            a = iri(rng.choice(concepts))
            return f"ObjectComplementOf({a})" if y < 0.2 else a
        if x < 0.5:
            return f"ObjectSomeValuesFrom({iri(rng.choice(roles))} {concept(depth - 1)})"
        if x < 0.65:
            return f"ObjectAllValuesFrom({iri(rng.choice(roles))} {concept(depth - 1)})"
        ops = [concept(depth - 1) for _ in range(rng.choice([2, 2, 3]))]
        if rng.random() < 0.4:  # repeated operand
            ops.append(rng.choice(ops))
            rng.shuffle(ops)
        return f"{'ObjectIntersectionOf' if x < 0.85 else 'ObjectUnionOf'}({' '.join(ops)})"

    def annotation():
        y = rng.random()
        if y < 0.35:
            return f"Annotation(<urn:x:source> {rng.choice(blanks)})"
        if y < 0.5:
            return f"Annotation(Annotation(rdfs:label {quoted(rng.choice(HARD_LITERALS))}) " \
                   f"rdfs:comment {quoted(rng.choice(HARD_LITERALS))})"
        lang = '@en' if rng.random() < 0.2 else ''
        return f"Annotation(rdfs:comment {quoted(rng.choice(HARD_LITERALS))}{lang})"

    def annotations():
        return "".join(annotation() + " " for _ in range(rng.choice([0, 0, 0, 1, 1, 2])))

    axioms = []
    for _ in range(rng.randint(3, 9)):
        kind = rng.random()
        if kind < 0.12:
            a, b = rng.sample(concepts, 2)
            ax = f"SubClassOf({annotations()}ObjectIntersectionOf({iri(a)} {iri(b)}) owl:Nothing)"
        elif kind < 0.2:
            ax = f"EquivalentClasses({annotations()}{iri(rng.choice(concepts))} {concept(2)})"
        elif kind < 0.3:
            ax = f"SubClassOf({annotations()}{concept(2)} {iri(rng.choice(concepts))})"
        else:
            ax = f"SubClassOf({annotations()}{iri(rng.choice(concepts))} {concept(3)})"
        axioms.append(ax)
    used_c = sorted({c for c in concepts if any(iri(c) in ax for ax in axioms)})
    used_r = sorted({r for r in roles if any(iri(r) in ax for ax in axioms)})

    other = []  # declarations and annotation assertions
    for c in used_c:
        if rng.random() < 0.4:
            other.append(f"Declaration({annotations()}Class({iri(c)}))")
        if rng.random() < 0.2:
            other.append(f"AnnotationAssertion({annotations()}rdfs:label {iri(c)} {quoted(rng.choice(HARD_LITERALS))})")
    for r in used_r:
        if rng.random() < 0.4:
            other.append(f"Declaration(ObjectProperty({iri(r)}))")
    for b in blanks:
        if rng.random() < 0.5:
            other.append(f"AnnotationAssertion(rdfs:label {b} {quoted(rng.choice(HARD_LITERALS))})")

    # imports: some of the axioms move to an imported ontology (blank nodes are local to a
    # document, so axioms with one stay in the main document)
    imports = {}
    if rng.random() < 0.3:
        moved = [ax for ax in axioms if "_:" not in ax and rng.random() < 0.4]
        if moved:
            imp_dir = os.path.join(out_dir, "imports")
            os.makedirs(imp_dir, exist_ok=True)
            path = os.path.join(imp_dir, f"case{i}_imp.owl")
            imports[path] = (f"Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n"
                             f"Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n"
                             f"Ontology(<urn:gemo-test:imp{i}>\n" + "\n".join(moved) + "\n)\n")
            axioms = [ax for ax in axioms if ax not in moved]
            other.insert(0, f"Import(<{pathlib.Path(os.path.realpath(path)).as_uri()}>)")

    sig_c = [c for c in used_c if not ASCII_WS & set(c)]
    sig_r = [r for r in used_r if not ASCII_WS & set(r)]
    sig_c = rng.sample(sig_c, rng.randint(1, max(1, len(sig_c) - 1))) if sig_c else []
    sig_r = rng.sample(sig_r, rng.randint(0, len(sig_r))) if sig_r else []
    imports_part = [o for o in other if o.startswith("Import(")]
    body = imports_part + [o for o in other if not o.startswith("Import(")] + axioms
    ont = ("Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n"
           "Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n"
           f"Ontology(<urn:gemo-test:case{i}>\n" + "\n".join(body) + "\n)\n")
    sig = " ".join(sig_c) + "\n" + " ".join(sig_r) + "\n"
    return ont, sig, imports


def main():
    out_dir, n = sys.argv[1], int(sys.argv[2])
    seed = int(sys.argv[3]) if len(sys.argv) > 3 and not sys.argv[3].startswith("--") else 0
    short = "--short-names" in sys.argv
    hard = "--hard" in sys.argv
    if short and hard:
        sys.exit("gen_random: --short-names and --hard exclude each other")
    os.makedirs(out_dir, exist_ok=True)
    # every file is created as a new one (mode "x": never an existing file, nor through a
    # symbolic link); an existing case name stops the generation before anything is written
    taken = [p for i in range(n) for p in (os.path.join(out_dir, f"case{i}.owl"), os.path.join(out_dir, f"case{i}.sig"),
                                           os.path.join(out_dir, "imports", f"case{i}_imp.owl"))
             if os.path.lexists(p)]
    if taken:
        sys.exit("gen_random: refusing to overwrite existing files: " + " ".join(taken[:5])
                 + (" ..." if len(taken) > 5 else ""))
    rng = random.Random(seed)

    for i in range(n):
        if hard:
            ont, sig, imports = hard_case(rng, out_dir, i)
            # newline="": LF, CR and CRLF inside literals are written as they are
            for path, text in imports.items():
                with open(path, "x", encoding="utf-8", newline="") as f:
                    f.write(text)
            with open(os.path.join(out_dir, f"case{i}.owl"), "x", encoding="utf-8", newline="") as f:
                f.write(ont)
            with open(os.path.join(out_dir, f"case{i}.sig"), "x", encoding="utf-8", newline="") as f:
                f.write(sig)
            continue
        n_c = rng.randint(3, 7)
        n_r = rng.randint(1, 3)
        if short:
            # deliberately include names that start with 'A', 'E' or 'D'
            concepts = [rng.choice(["A", "E", "D", "B", "C"]) + str(k) for k in range(n_c)]
            concepts = list(dict.fromkeys(concepts))
            roles = [rng.choice(["r", "s", "Ehas", "Arel", "Dpart"]) + str(k) for k in range(n_r)]
            iri = lambda x: f"<{x}>"
            full = lambda x: x
        else:
            concepts = [f"C{k}" for k in range(n_c)]
            roles = [f"r{k}" for k in range(n_r)]
            iri = lambda x: f"<{NS}{x}>"
            full = lambda x: NS + x

        def concept(depth):
            x = rng.random()
            if depth <= 0 or x < 0.35:
                a = iri(rng.choice(concepts))
                return f"ObjectComplementOf({a})" if rng.random() < 0.15 else a
            if x < 0.55:
                return f"ObjectSomeValuesFrom({iri(rng.choice(roles))} {concept(depth - 1)})"
            if x < 0.72:
                return f"ObjectAllValuesFrom({iri(rng.choice(roles))} {concept(depth - 1)})"
            a, b = concept(depth - 1), concept(depth - 1)
            while a == b:  # OWL API merges equal operands; keep the input canonical
                b = concept(depth - 1)
            if x < 0.86:
                return f"ObjectIntersectionOf({a} {b})"
            return f"ObjectUnionOf({a} {b})"

        axioms = []
        for _ in range(rng.randint(3, 9)):
            kind = rng.random()
            if kind < 0.12:
                a, b = rng.sample(concepts, 2)
                axioms.append(f"SubClassOf(ObjectIntersectionOf({iri(a)} {iri(b)}) owl:Nothing)")
            elif kind < 0.2:
                a = rng.choice(concepts)
                axioms.append(f"EquivalentClasses({iri(a)} {concept(2)})")
            elif kind < 0.3:
                axioms.append(f"SubClassOf({concept(2)} {iri(rng.choice(concepts))})")
            else:
                axioms.append(f"SubClassOf({iri(rng.choice(concepts))} {concept(3)})")

        used_c = sorted({c for c in concepts if any(iri(c) in ax for ax in axioms)})
        used_r = sorted({r for r in roles if any(iri(r) in ax for ax in axioms)})
        k_c = rng.randint(1, max(1, len(used_c) - 1)) if used_c else 0
        sig_c = rng.sample(used_c, k_c) if used_c else []
        sig_r = rng.sample(used_r, rng.randint(0, len(used_r))) if used_r else []

        with open(os.path.join(out_dir, f"case{i}.owl"), "x") as f:
            f.write("Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n")
            f.write("Ontology(\n" + "\n".join(axioms) + "\n)\n")
        with open(os.path.join(out_dir, f"case{i}.sig"), "x") as f:
            f.write(" ".join(full(c) for c in sig_c) + "\n")
            f.write(" ".join(full(r) for r in sig_r) + "\n")


if __name__ == "__main__":
    main()
