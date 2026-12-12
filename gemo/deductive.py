"""Deductive module dm_Sigma(O) (paper, Theorem 6) as a subset of the axioms of O.

The pipeline traces the inferences that produced gm* back to clauses of cl(O)
(horn_encoding / mapback2sub_ont). Those are clauses, not axioms of O. Here every traced
clause is mapped to the axiom of O it was obtained from:

* a clause containing a negative definer (not D or C) belongs to the same axiom as a clause
  containing the literal Qr.D (preferably one used in the traced inferences), so we walk up to
  a "top-level" clause (one without negative definers);
* every axiom of the imports closure of O is normalised on its own (GemoTools split-normalise,
  same normaliser); its top-level clauses, with definers D replaced by (a structural key of)
  C_D, identify it. The traced top-level clauses of cl(O) are keyed the same way and looked up.
"""
import os
import shutil

from .hypergraph_ont import (CLAUSES_JAR, Hypergraph_ont, JavaTimeout, _INTERNAL_DEFINER,
                             remaining, run_java)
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


_INTERN = {}


def _definer_key(table, D, memo):
    """Structural, hash-consed key of C_D (from the LazyCD snapshot of unfold_D): equal for
    definers whose C_D are equal up to the order of conjuncts and disjuncts. Its size is linear
    in cl(O), while the string of C_D can be exponentially large."""
    if D in memo:
        return memo[D]
    conjuncts = []
    for parts in table.conjuncts[D]:
        if not parts:
            key = 'owl:Nothing'
            break
        conjuncts.append(frozenset(p if isinstance(p, str) else (p[0], p[1], _definer_key(table, p[2], memo))
                                   for p in parts))
    else:
        key = frozenset(conjuncts) if conjuncts else 'owl:Thing'
    if not isinstance(key, str):
        key = _INTERN.setdefault(key, len(_INTERN))
    memo[D] = key
    return key


def _clause_key(h, e_id, memo):
    """Order-insensitive key of a clause without negative definers, with definers D replaced
    by (the structural key of) C_D; plays the role of canonical_axiom(edges2axiom(e, 'gmStar'))."""
    tail = set(h.get_hyperedge_tail(e_id))
    if len(tail) > 1:
        tail.discard(0)
    head = set(h.get_hyperedge_head(e_id))
    if len(head) > 1:
        head.discard(-1)

    def lit(n):
        if n == 0:
            return 'owl:Thing'
        if n == -1:
            return 'owl:Nothing'
        if isinstance(n, int):
            return h.id2concept[n]
        D, r = h.get_role_and_definer(n)
        return ('some' if 'E' in n else 'all', h.role_name(r), _definer_key(h.D2CD, D, memo))

    return frozenset(lit(n) for n in tail), frozenset(lit(n) for n in head)


def _has_negative_definer(h, e_id):
    return any(isinstance(n, str) and _INTERNAL_DEFINER.match(n) for n in h.get_hyperedge_tail(e_id))


def _top_level_keys(h, edges):
    keys, memo = set(), {}
    for e in edges:
        if not _has_negative_definer(h, e):
            keys.add(_clause_key(h, e, memo))
    return keys


def _top_level_ancestors(h, e_id, traced=frozenset()):
    """Top-level clauses of cl(O) that the traced clause e_id needs in dm: only real
    provenance, i.e. the traced clauses themselves. A traced top-level clause (no negative
    definer) is returned. A clause with a negative definer, not D u C, needs no axiom at all:
    the axioms of dm are matched with the traced top-level clauses read with every definer D
    as C_D (the conjunction of all clauses not D u C_j of cl(O), as in gm/gm*), so every model
    of dm, with D interpreted as C_D, satisfies the traced top-level clauses, and every clause
    not D u C of cl(O) holds there trivially (C is a conjunct of C_D). Hence it satisfies all
    traced clauses, so everything derived from them, i.e. gm* (whose definers are written as
    C_D), and dm entails every Sigma-entailment of O. A clause with Q r.D that took part in
    the derivation is traced itself (and handled here directly); adding the untraced parents
    of D (the earlier fallback) pulled unrelated axioms into dm when the clausifier shares D
    between several axioms."""
    if any(isinstance(n, str) and _INTERNAL_DEFINER.match(n) for n in h.get_hyperedge_tail(e_id)):
        return set()
    return {e_id}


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


def deductive_module_axioms(h, traced_clauses, ontology_path, workspace, deadline=None):
    """Return dm_Sigma(O) as an OWL functional-syntax document (subset of O's logical axioms)."""
    split_dir = os.path.join(workspace, "split")
    shutil.rmtree(split_dir, ignore_errors=True)  # stale files of an earlier run
    run_java(["-cp", os.pathsep.join([CLAUSES_JAR, TOOLS_JAR]), "GemoTools", "split-normalise",
              os.path.abspath(ontology_path), split_dir], timeout=remaining(deadline))
    with open(os.path.join(split_dir, "count.txt"), encoding="utf-8") as f:
        n_axioms = int(f.read().strip())

    key2axioms = {}
    for i in range(n_axioms):
        if deadline is not None and remaining(deadline) <= 0:
            raise JavaTimeout("time limit reached while computing the deductive module")
        cl = os.path.join(split_dir, f"axiom_{i}.cl")
        if not os.path.exists(cl):
            continue
        g = _Clauses(cl)
        for key in _top_level_keys(g, g.get_hyperedge_id_set()):
            key2axioms.setdefault(key, []).append(i)

    top, traced = set(), frozenset(traced_clauses)
    for e in traced_clauses:
        if h.has_hyperedge_id(e):
            top |= _top_level_ancestors(h, e, traced)

    chosen, unmatched, memo = set(), [], {}
    for e in sorted(top):
        key = _clause_key(h, e, memo)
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
