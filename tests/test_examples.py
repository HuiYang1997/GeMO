"""End-to-end tests on the examples of the paper (Yang et al., IJCAI 2023).

Run with:  python -m pytest tests   (needs Java on the PATH)
"""
import os
import re

import pytest

from gemo import compute_general_module
from gemo.hypergraph_ont import canonical_axiom
from gemo.horn_encoding import horn_encoding
from gemo.resolution import subH

HERE = os.path.dirname(os.path.abspath(__file__))
EXAMPLES = os.path.join(HERE, os.pardir, "examples")


def axioms(text):
    """The logical axioms of a functional-syntax ontology text, as canonical keys."""
    return {canonical_axiom(line.strip()) for line in text.splitlines()
            if re.match(r"\s*(SubClassOf|EquivalentClasses|DisjointClasses)\(", line)}


def run(name, **kw):
    ont = os.path.join(EXAMPLES, name + ".owl")
    sig = os.path.join(EXAMPLES, name + ".sig")
    result = compute_general_module(ont, sig, timeout=300, **kw)
    assert result.status == "ok", result.message
    return result


def test_example1_gm_star():
    # Example 1 / Table 1: forgetting B1..B4 and s. The paper's result
    # A1 <= E r.(not A2 u A3) u E r.A4 is written with the existential restrictions on r merged
    # (E r.C u E r.D = E r.(C u D))
    result = run("paper_example1")
    assert axioms(result.gm_star) == axioms(
        "SubClassOf(<A1> ObjectSomeValuesFrom(<r> ObjectUnionOf(ObjectComplementOf(<A2>) <A3> <A4>)))")


def test_example1_deductive_module():
    result = run("paper_example1")
    with open(os.path.join(EXAMPLES, "paper_example1.owl")) as f:
        whole = axioms(f.read())
    # every axiom of O is needed for the entailment of Example 1
    assert axioms(result.deductive_module) == whole


def test_example8_forall_bottom():
    # Example 8: conD-Elim must keep the literal "all r.bot"
    result = run("paper_example8")
    assert axioms(result.gm_star) == axioms(
        "SubClassOf(ObjectIntersectionOf(<A> <A1>) ObjectAllValuesFrom(<r> owl:Nothing))")


def test_general_module_is_written():
    result = run("paper_example1", general_module=True)
    assert result.gm is not None and "SubClassOf(" in result.gm


def test_canon_clause():
    assert subH.canon_clause({0, 5}, {-1, 7}) == ({5}, {7})
    assert subH.canon_clause({0}, {-1}) == ({0}, {-1})
    assert subH.canon_clause(set(), set()) == ({0}, {-1})
    assert subH.canon_clause({5}, {5}) is None       # tautology
    assert subH.canon_clause({5}, {0}) is None       # C <= top
    assert subH.canon_clause({-1}, {7}) is None      # bot <= C


def test_horn_search_is_iterative_and_minimal():
    h = horn_encoding()
    h.add_iniitial("a")
    h.add_iniitial("b")
    h.add_iniitial("c")
    h.add_inferences(["a", "b"], "x0")
    # a long chain: deep recursion used to fail here
    for i in range(1, 5000):
        h.add_inferences([f"x{i - 1}"], f"x{i}")
    h.add_inferences(["c"], "x4999")       # a smaller derivation recorded later
    assert h.search("x4999") == {"c"}
    h.add_inferences(["x4999"], "Final")
    assert h.search_all("Final") == {"c"}
