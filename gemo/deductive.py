"""Deductive module dm_Sigma(O) (paper, Theorem 6) as a subset of the axioms of O.

The pipeline traces the inferences that produced gm* back to clauses of cl(O)
(horn_encoding / mapback2sub_ont). Those are clauses, not axioms of O. Here every traced
clause is mapped to the axiom of O it was obtained from:

* a clause containing a negative definer (not D or C) belongs to the same axiom as the unique
  clause containing the literal Qr.D, so we walk up to a "top-level" clause (one without
  negative definers);
* every axiom of O is normalised on its own (GemoTools split-normalise, same normaliser); its
  top-level clauses, with definers D replaced by C_D, identify it. The traced top-level clauses
  of cl(O) are rendered the same way and looked up.
"""
import os

from .hypergraph_ont import (CLAUSES_JAR, Hypergraph_ont, _INTERNAL_DEFINER, canonical_axiom, run_java)
from .tools import log

TOOLS_JAR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "jars", "gemo-tools.jar")

HEADER = ("Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n"
          "Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n"
          "Prefix(xml:=<http://www.w3.org/XML/1998/namespace>)\n"
          "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n"
          "Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n\n")


class _Clauses(Hypergraph_ont):
    def __init__(self, path):
        super().__init__()
        self.load(path)
        for D in list(self.D2QrD):
            self.unfold_D(D)


def _has_negative_definer(h, e_id):
    return any(isinstance(n, str) and _INTERNAL_DEFINER.match(n) for n in h.get_hyperedge_tail(e_id))


def _top_level_keys(h, edges):
    keys = set()
    for e in edges:
        if not _has_negative_definer(h, e):
            keys.add(canonical_axiom(h.edges2axiom(e, 'gmStar')))
    return keys


def _top_level_ancestors(h, e_id):
    """Top-level clauses of cl(O) that the clause e_id belongs to."""
    result, seen, todo = set(), set(), [e_id]
    while todo:
        e = todo.pop()
        if e in seen:
            continue
        seen.add(e)
        definers = [n for n in h.get_hyperedge_tail(e) if isinstance(n, str) and _INTERNAL_DEFINER.match(n)]
        if not definers:
            result.add(e)
            continue
        for D in definers:
            for QrD in h.D2QrD.get(D, ()):
                if h.has_node(QrD):
                    todo.extend(h.get_backward_star(QrD))
    return result


def _axiom_lines(path):
    lines = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if (not s or s.startswith("#") or s.startswith("Prefix(") or s.startswith("Ontology(")
                    or s == ")" or s.startswith("Declaration(")):
                continue
            lines.append(s)
    return lines


def deductive_module_axioms(h, traced_clauses, ontology_path, workspace):
    """Return dm_Sigma(O) as an OWL functional-syntax document (subset of O's logical axioms)."""
    split_dir = os.path.join(workspace, "split")
    run_java(["-cp", os.pathsep.join([CLAUSES_JAR, TOOLS_JAR]), "GemoTools", "split-normalise",
              os.path.abspath(ontology_path), split_dir])
    with open(os.path.join(split_dir, "count.txt")) as f:
        n_axioms = int(f.read().strip())

    key2axioms = {}
    for i in range(n_axioms):
        cl = os.path.join(split_dir, f"axiom_{i}.cl")
        if not os.path.exists(cl):
            continue
        g = _Clauses(cl)
        for key in _top_level_keys(g, g.get_hyperedge_id_set()):
            key2axioms.setdefault(key, []).append(i)

    top = set()
    for e in traced_clauses:
        if h.has_hyperedge_id(e):
            top |= _top_level_ancestors(h, e)

    chosen, unmatched = set(), []
    for e in sorted(top):
        key = canonical_axiom(h.edges2axiom(e, 'gmStar'))
        if key in key2axioms:
            chosen.add(key2axioms[key][0])
        else:
            unmatched.append(h.edges2axiom(e, 'gmStar'))
    if unmatched:
        # should not happen; keep the result sound by reporting it
        raise RuntimeError("deductive module: could not map clauses to axioms of O: " + "; ".join(unmatched[:5]))

    body = []
    for i in sorted(chosen):
        body.extend(_axiom_lines(os.path.join(split_dir, f"axiom_{i}.owl")))
    log("deductive module axioms:", len(body))
    return HEADER + "Ontology(\n" + "\n".join(body) + ("\n" if body else "") + ")\n"
