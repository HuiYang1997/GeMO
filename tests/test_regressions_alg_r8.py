"""Regression tests for the eighth audit round (group alg: reproducibility).

Run with:  python -m pytest tests   (needs Java on the PATH)

The results must not depend on Python's string-hash seed (see also tests/test_determinism.py,
which compares whole runs under several explicit seeds) nor on the speed of the machine.
"""
import itertools
import os
import time

from gemo import compute_general_module
from gemo.resolution import subH

P = "http://x.org/"


def graph(type='sub'):
    h = subH(type=type)
    h.horn_coding.add_iniitial("x")
    return h


def add(h, tail, head):
    h.add_hyperedge(set(tail), set(head))
    e = h.get_hyperedge_id(set(tail), set(head))
    h.horn_coding.add_iniitial(f"{h.type}:{e}")
    return e


def E(r, D):
    return frozenset(['E', r, D])


# --- io#12: no wall-clock budget in the subsumption pass -----------------------------------------

def test_subsumption_pass_does_not_depend_on_elapsed_time(monkeypatch):
    # before: deleteRedundantEdges stopped once 10 seconds had elapsed, so on a slow or loaded
    # machine the subsumed clauses stayed (and with them other proofs in dm)
    h = graph()
    for i in range(200):
        add(h, {1}, {10 + i})
    victim = add(h, {1}, {10, 5})
    clock = itertools.count(0, 1000)
    monkeypatch.setattr(time, "monotonic", lambda: float(next(clock)))
    monkeypatch.setattr(time, "time", lambda: float(next(clock)))
    h.deleteRedundantEdges()
    monkeypatch.undo()
    assert not h.has_hyperedge_id(victim)
    assert len(h.get_hyperedge_id_set()) == 200


def test_subsumption_pass_work_bound_is_a_count():
    def build():
        h = graph()
        for i in range(50):
            add(h, {1}, {10 + i})
        add(h, {1}, {10, 5})
        return h
    h = build()
    h.deleteRedundantEdges(work_limit=0)       # used up at once: nothing deleted
    assert len(h.get_hyperedge_id_set()) == 51
    h = build()
    h.deleteRedundantEdges(work_limit=10 ** 6)
    assert len(h.get_hyperedge_id_set()) == 50


def test_timed_example_dm(tmp_path):
    # io#12: A <= E r.X, X n P <= E s.B, B <= bot, X n P <= Q; the subsumed clause with Q must be
    # deleted before D-Prop, so that dm does not contain the fourth axiom
    ont, sig = tmp_path / "o.owl", tmp_path / "o.sig"
    ont.write_text("Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\nOntology(\n"
                   "SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:r> <urn:X>))\n"
                   "SubClassOf(ObjectIntersectionOf(<urn:X> <urn:P>) ObjectSomeValuesFrom(<urn:s> <urn:B>))\n"
                   "SubClassOf(<urn:B> owl:Nothing)\n"
                   "SubClassOf(ObjectIntersectionOf(<urn:X> <urn:P>) <urn:Q>)\n)\n")
    sig.write_text("urn:A urn:P urn:Q\nurn:r urn:s\n")
    result = compute_general_module(str(ont), str(sig))
    assert result.status == "ok", result.message
    assert "<urn:Q>" not in result.deductive_module
    assert result.stats["dm"]["axioms"] == 3


# --- alg#3, io#11: first derivations in a run-independent order --------------------------------

def test_concept_elimination_records_the_first_premises_in_creation_order():
    # A <= X, B <= X, A n B n X <= C: both pairs give A n B <= C; the pair with the older clause
    # is recorded (before: the pair that set iteration of edge ids gave first)
    h = graph()
    e1 = add(h, {1}, {5})
    add(h, {2}, {5})
    e3 = add(h, {1, 2, 5}, {3})
    new = h.forget_one(5, None, None)
    (e,) = new
    assert h.horn_coding.clauses[f"sub:{e}"] == {frozenset({f"sub:{e1}", f"sub:{e3}"})}


def test_definer_propagation_in_name_order():
    # A <= E r.D1, A <= E r.D2, no clause for D1, D2: both become A <= E r.top, recorded from the
    # clause of D1 (before: from the definer that set iteration gave first)
    h = graph()
    h.sig_r = {"r1"}
    h.id2role = {"r1": P + "r"}
    h.id2concept = {1: P + "A"}
    e1 = add(h, {1}, {E("r1", "D1")})
    add(h, {1}, {E("r1", "D2")})
    h.add_node("D1")
    h.add_node("D2")
    h.D_prop({"D2", "D1"})
    (e,) = h.get_hyperedge_id_set()
    assert h.horn_coding.clauses[f"sub:{e}"] == {frozenset({f"sub:{e1}"})}


def test_horn_tie_break_accepts_conflict_atoms():
    # premise sets of one atom may mix edge atoms (strings) and conflicts of D_Sigma(O)
    # (frozensets of definers); their run-independent order must not compare the two types
    from gemo.horn_encoding import horn_encoding
    he = horn_encoding()
    he.add_iniitial("e1")
    he.add_iniitial("e2")
    he.add_inferences(["e1"], frozenset({"D1", "D2"}))
    he.add_inferences(["e2"], "sub:e1")
    he.add_inferences([frozenset({"D1", "D2"})], "sub:e1")
    he.add_inferences(["sub:e1"], "Final")
    assert he.search_all("Final") == {"e2"}   # equal costs: the first premise set in key order
