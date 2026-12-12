"""Generate small random ALC ontologies (OWL functional syntax) and signatures.

Usage: python gen_random.py OUT_DIR N [SEED] [--short-names]

For every i < N writes OUT_DIR/case{i}.owl and OUT_DIR/case{i}.sig.  The
signature file uses the GeMo format: first line concept names, second line
role names, both separated by single spaces.
"""
import os
import random
import sys

NS = "http://example.org/gemo-test#"


def main():
    out_dir, n = sys.argv[1], int(sys.argv[2])
    seed = int(sys.argv[3]) if len(sys.argv) > 3 and not sys.argv[3].startswith("--") else 0
    short = "--short-names" in sys.argv
    os.makedirs(out_dir, exist_ok=True)
    rng = random.Random(seed)

    for i in range(n):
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

        with open(os.path.join(out_dir, f"case{i}.owl"), "w") as f:
            f.write("Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n")
            f.write("Ontology(\n" + "\n".join(axioms) + "\n)\n")
        with open(os.path.join(out_dir, f"case{i}.sig"), "w") as f:
            f.write(" ".join(full(c) for c in sig_c) + "\n")
            f.write(" ".join(full(r) for r in sig_r) + "\n")


if __name__ == "__main__":
    main()
