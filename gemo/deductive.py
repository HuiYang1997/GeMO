"""Deductive module dm_Sigma(O) (paper, Theorem 6) as a subset of the axioms of O.

The pipeline traces the inferences that produced gm* back to clauses of cl(O)
(horn_encoding / mapback2sub_ont). Those are clauses, not axioms of O. Here every traced
clause is mapped to the axiom of O it was obtained from:

* only the traced "top-level" clauses (those without a negative definer) need an axiom; a
  clause not D or C holds trivially once D is read as C_D (see _top_level_ancestors);
* every axiom of the imports closure of O is normalised on its own (GemoTools split-normalise,
  same normaliser); its top-level clauses, with definers D replaced by (a structural key of)
  C_D, identify it. The traced top-level clauses of cl(O) are keyed the same way and looked up.
"""
import os
import shutil

from .hypergraph_ont import (CLAUSES_JAR, Hypergraph_ont, JavaTimeout, LazyCD, _INTERNAL_DEFINER,
                             remaining, run_java)
from .api import java_path
from .tools import log

TOOLS_JAR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "jars", "gemo-tools.jar")

HEADER = ("Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n"
          "Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n"
          "Prefix(xml:=<http://www.w3.org/XML/1998/namespace>)\n"
          "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n"
          "Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n\n")


class _ConjunctTable(LazyCD):
    """The part of LazyCD that the structural keys need (_definer_keys reads only conjuncts):
    the conjuncts of every definer, without building (factoring) the expression of C_D."""

    def define(self, D, conjuncts):
        self.conjuncts[D] = conjuncts
        self.lengths[D] = 0   # marks D as unfolded (unfold_D); the length is never used here


class _Clauses(Hypergraph_ont):
    def __init__(self, path):
        super().__init__()
        self.D2CD = _ConjunctTable()
        self.load(path)
        for D in list(self.D2QrD):
            self.unfold_D(D)


# tagged keys: internal top / bottom, class names and restrictions can never be equal
# (a class with the IRI owl:Nothing is not owl:Nothing)
_TOP, _BOTTOM = ('top',), ('bottom',)


def _definer_keys(table, roots, memo, intern):
    """Structural, hash-consed keys of C_D (from the LazyCD snapshot of unfold_D) for the
    definers in roots and below them, stored in memo: equal for definers whose C_D are equal up
    to the order of conjuncts and disjuncts. A key's size is linear in cl(O), while the string of
    C_D can be exponentially large. intern (one table per deductive-module computation) numbers
    the distinct structures. Child first, without recursion."""
    stack = [(D, False) for D in roots if D not in memo]
    while stack:
        D, done = stack.pop()
        if D in memo:
            continue
        if not done:
            stack.append((D, True))
            stack.extend((p[2], False) for parts in table.conjuncts[D] for p in parts
                         if not isinstance(p, str) and p[2] not in memo)
            continue
        conjuncts, key = [], None
        for parts in table.conjuncts[D]:
            if not parts:
                key = _BOTTOM
                break
            # a part is a rendered literal "<IRI>" / "(not <IRI>)" or a restriction triple
            conjuncts.append(frozenset(p if isinstance(p, str) else ('restriction', p[0], p[1], memo[p[2]])
                                       for p in parts))
        if key is None:
            key = ('filler', intern.setdefault(frozenset(conjuncts), len(intern))) if conjuncts else _TOP
        memo[D] = key


def _clause_key(h, e_id, memo, intern):
    """Order-insensitive key of a clause without negative definers, with definers D replaced
    by (the structural key of) C_D; plays the role of canonical_axiom(edges2axiom(e, 'gmStar'))."""
    tail = set(h.get_hyperedge_tail(e_id))
    if len(tail) > 1:
        tail.discard(0)
    head = set(h.get_hyperedge_head(e_id))
    if len(head) > 1:
        head.discard(-1)
    restrictions = [h.get_role_and_definer(n) for n in head if isinstance(n, frozenset)]
    _definer_keys(h.D2CD, [D for D, _ in restrictions], memo, intern)

    def lit(n):
        if n == 0:
            return _TOP
        if n == -1:
            return _BOTTOM
        if isinstance(n, int):
            return ('class', h.id2concept[n])
        D, r = h.get_role_and_definer(n)
        return ('restriction', 'some' if 'E' in n else 'all', h.role_name(r), memo[D])

    return frozenset(lit(n) for n in tail), frozenset(lit(n) for n in head)


def _has_negative_definer(h, e_id):
    return any(isinstance(n, str) and _INTERNAL_DEFINER.match(n) for n in h.get_hyperedge_tail(e_id))


def _top_level_keys(h, edges, intern):
    keys, memo = set(), {}
    for e in edges:
        if not _has_negative_definer(h, e):
            keys.add(_clause_key(h, e, memo, intern))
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


def deductive_module_axioms(h, traced_clauses, snapshot, workspace, deadline=None):
    """dm_Sigma(O): the axioms of O (exactly as in O, with their annotations) that the traced
    clauses come from. snapshot: the api.Snapshot of the run (the ontology GeMo read and its
    renamings). Returns (OWL functional-syntax document, number of axioms)."""
    if not traced_clauses:
        return HEADER + "Ontology(\n)\n", 0
    split_dir = os.path.join(workspace, "split")
    shutil.rmtree(split_dir, ignore_errors=True)  # stale files of an earlier run
    run_java(["-cp", os.pathsep.join([CLAUSES_JAR, TOOLS_JAR]), "GemoTools", "split-normalise",
              java_path(snapshot.path), java_path(split_dir)], timeout=remaining(deadline))
    with open(os.path.join(split_dir, "count.txt"), encoding="utf-8") as f:
        n_axioms = int(f.read().strip())

    intern = {}   # numbering of the C_D structures, shared by the keys of O and of its axioms
    key2axioms = {}
    for i in range(n_axioms):
        if deadline is not None and remaining(deadline) <= 0:
            raise JavaTimeout("time limit reached while computing the deductive module")
        cl = os.path.join(split_dir, f"axiom_{i}.cl")
        if not os.path.exists(cl):
            continue
        g = _Clauses(cl)
        for key in _top_level_keys(g, g.get_hyperedge_id_set(), intern):
            key2axioms.setdefault(key, []).append(i)

    top, traced = set(), frozenset(traced_clauses)
    for e in traced_clauses:
        if h.has_hyperedge_id(e):
            top |= _top_level_ancestors(h, e, traced)

    chosen, unmatched, memo = set(), [], {}
    for e in sorted(top):
        key = _clause_key(h, e, memo, intern)
        if key in key2axioms:
            chosen.add(key2axioms[key][0])
        else:
            unmatched.append(h.edges2axiom(e, 'gmStar'))
    if unmatched:
        # should not happen; keep the result sound by reporting it
        raise RuntimeError("deductive module: could not map clauses to axioms of O: " + "; ".join(unmatched[:5]))

    # Java writes dm from the axiom objects of one reading of the snapshot, undoing the renamings
    # of the snapshot on the OWL objects (literals, annotations and anonymous individuals stay
    # exactly as in O), with the declaration axioms of O for its entities
    indices = os.path.join(workspace, "dm_axioms.txt")
    out = os.path.join(workspace, "dm.owl")
    with open(indices, "w", encoding="utf-8") as f:
        f.write("".join(f"{i}\n" for i in sorted(chosen)))
    run_java(["-cp", os.pathsep.join([CLAUSES_JAR, TOOLS_JAR]), "GemoTools", "write-module",
              java_path(snapshot.path), java_path(split_dir), java_path(indices), java_path(snapshot.map_path),
              java_path(out)], timeout=remaining(deadline))
    # newline="": literals may contain CR and CRLF, which must reach the output unchanged
    with open(out, encoding="utf-8", newline="") as f:
        text = f.read()
    with open(out + ".count", encoding="utf-8") as f:
        count = int(f.read().strip())
    log("deductive module axioms:", count)
    return text, count
