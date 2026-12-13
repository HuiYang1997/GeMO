"""Regression tests for the third audit round (output side: rendering, lengths, D-Prop
representation, the goal of the deductive-module trace; group out).

Run with:  python -m pytest tests   (needs Java on the PATH)
"""
import os
import re
import tempfile
import time

from gemo import compute_general_module
from gemo.hypergraph_ont import ExprTable, Hypergraph_ont, canonical_axiom

P = "Prefix(:=<http://e/>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\nOntology(\n"


def axioms(text):
    return sorted((canonical_axiom(line.strip()) for line in text.splitlines()
                   if re.match(r"\s*(SubClassOf|EquivalentClasses|DisjointClasses)\(", line)), key=repr)


def ax(*lines):
    return sorted((canonical_axiom(line) for line in lines), key=repr)


def run(ontology, signature, **kw):
    with tempfile.TemporaryDirectory() as d:
        ont, sig = os.path.join(d, "o.owl"), os.path.join(d, "o.sig")
        with open(ont, "w") as f:
            f.write(P + ontology + "\n)\n")
        with open(sig, "w") as f:
            f.write(signature)
        result = compute_general_module(ont, sig, timeout=kw.pop("timeout", 120), **kw)
    assert result.status == "ok", result.message
    return result


# --- names are copied, never re-read (io-api-plugin#1, definer-elim-output#2) -----------------

# every constructor spelling of the internal syntax, inside class IRIs (the OWL API's functional
# syntax parser accepts IRIs with spaces and parentheses)
SPELLINGS = ["(and ", "(or ", "(some ", "(all ", "(not ", "(implies ", "(equivalent ",
             "(and(or (not ", " owl:Thing) ", "\"q' #(some "]


def test_constructor_spellings_inside_iris_are_kept():
    # A_k <= E s.N_k, N_k <= E r.N_k with Sigma = {A_k, r, s}: the recursive definer of N_k stays,
    # so gm and gm* write C_D = N_k, i.e. the IRI N_k itself (it used to be rewritten, e.g.
    # <urn:B(or C)> -> <urn:BObjectUnionOf(C)>, a fresh name: unsound)
    names = [f"urn:n{k}{sp}x" for k, sp in enumerate(SPELLINGS)]
    onto = "\n".join(f"SubClassOf(:A{k} ObjectSomeValuesFrom(:s <{n}>))\n"
                     f"SubClassOf(<{n}> ObjectSomeValuesFrom(:r <{n}>))" for k, n in enumerate(names))
    sig = " ".join(f"http://e/A{k}" for k in range(len(names))) + "\nhttp://e/r http://e/s\n"
    result = run(onto, sig, general_module=True)
    expected = ax(*[line for k, n in enumerate(names) for line in (
        f"SubClassOf(<http://e/A{k}> ObjectSomeValuesFrom(<http://e/s> <{n}>))",
        f"SubClassOf(<{n}> ObjectSomeValuesFrom(<http://e/r> <{n}>))")])
    assert axioms(result.gm_star) == expected
    assert axioms(result.gm) == expected
    for n in names:
        assert f"<{n}>" in result.gm_star and f"<{n}>" in result.gm


def test_constructor_spellings_in_roles_and_propagated_fillers():
    # names of Sigma with parentheses and quotes (a signature file cannot hold spaces) inside a
    # filler built by D-Prop, and a forgotten class with constructor words inside C_D (gm)
    onto = ("SubClassOf(:A ObjectSomeValuesFrom(<urn:r(some> ObjectIntersectionOf(<urn:B(and y)> "
            "ObjectSomeValuesFrom(:s <urn:X(not z)>))))\n"
            "SubClassOf(<urn:X(not z)> ObjectAllValuesFrom(<urn:r(all> <urn:C(implies>))\n"
            "SubClassOf(<urn:X(not z)> <urn:\"D'#(equivalent>)\n")
    sig = "http://e/A urn:C(implies urn:\"D'#(equivalent\nurn:r(some urn:r(all http://e/s\n"
    result = run(onto, sig, general_module=True)
    assert axioms(result.gm_star) == ax(
        "SubClassOf(<http://e/A> ObjectSomeValuesFrom(<urn:r(some> ObjectSomeValuesFrom(<http://e/s> "
        "ObjectIntersectionOf(<urn:\"D'#(equivalent> ObjectAllValuesFrom(<urn:r(all> <urn:C(implies>)))))")
    assert "<urn:B(and y)>" in result.gm and "<urn:X(not z)>" in result.gm
    assert "ObjectIntersectionOf(y)" not in result.gm and "ObjectComplementOf(z)" not in result.gm


# --- tautologies (io-api-plugin#23, definer-elim-output#11) -----------------------------------

def test_reflexive_inclusion_of_a_union_is_not_written():
    result = run("SubClassOf(:A ObjectSomeValuesFrom(:r ObjectUnionOf(:B :C)))",
                 "http://e/A http://e/B http://e/C\nhttp://e/r\n", general_module=True)
    expected = ax("SubClassOf(<http://e/A> ObjectSomeValuesFrom(<http://e/r> ObjectUnionOf(<http://e/B> <http://e/C>)))")
    assert axioms(result.gm) == expected
    assert axioms(result.gm_star) == expected
    assert result.stats["gm"]["length"] == 4


def test_is_tautology_cases():
    E = ExprTable()
    B, C, D = E.name("<B>"), E.name("<C>"), E.name("<D>")
    b_or_c = E.disj([B, C])
    assert E.is_tautology(b_or_c, b_or_c)
    assert E.is_tautology(E.conj([b_or_c, D]), E.disj([B, C, D]))     # (B u C) n D <= B u C u D
    assert E.is_tautology(E.conj([B, C, D]), E.disj([E.conj([B, C]), D]))  # dual
    some = E.quant('some', 'r', b_or_c)
    assert E.is_tautology(some, some)
    assert not E.is_tautology(b_or_c, B)
    assert not E.is_tautology(B, E.conj([B, C]))


# --- the written axiom and its length come from the same expressions (definer-elim-output#12) -

def test_duplicate_operands_after_substitution_are_written_once():
    result = run("SubClassOf(:A ObjectSomeValuesFrom(:s ObjectUnionOf(:X ObjectSomeValuesFrom(:r :B))))\n"
                 "SubClassOf(:X ObjectSomeValuesFrom(:r :B))",
                 "http://e/A http://e/B\nhttp://e/r http://e/s\n", general_module=True)
    assert axioms(result.gm) == ax(
        "SubClassOf(<http://e/A> ObjectSomeValuesFrom(<http://e/s> ObjectUnionOf(<http://e/X> "
        "ObjectSomeValuesFrom(<http://e/r> <http://e/B>))))",
        "SubClassOf(ObjectUnionOf(<http://e/X> ObjectSomeValuesFrom(<http://e/r> <http://e/B>)) "
        "ObjectSomeValuesFrom(<http://e/r> <http://e/B>))")
    assert result.stats["gm"]["length"] == 10
    assert result.stats["gm"]["max_axiom_length"] == 5


# --- getLength of an explicitly empty set (definer-elim-output#13) ----------------------------

def test_get_length_of_empty_edge_set():
    h = Hypergraph_ont()
    h.concepts2id = {"http://e/A": 1, "http://e/B": 2}
    h.id2concept = {1: "http://e/A", 2: "http://e/B"}
    h.add_hyperedge({1}, {2})
    assert h.getLength() == (1, 2, 2)
    assert h.getLength(set()) == (0, 0, 0)


# --- same-role restrictions are merged (definer-elim-output#8) --------------------------------

def test_merge_same_role_restrictions():
    E = ExprTable()
    P, Q, X = E.name("<P>"), E.name("<Q>"), E.name("<X>")
    a = E.conj([E.quant('all', 'r', E.conj([P, X])), E.quant('all', 'r', E.conj([Q, X])), E.quant('all', 's', P)])
    assert a == E.conj([E.quant('all', 'r', E.conj([P, Q, X])), E.quant('all', 's', P)])
    assert E.ofn(a) == ("ObjectIntersectionOf(ObjectAllValuesFrom(<r> ObjectIntersectionOf(<P> <Q> <X>)) "
                        "ObjectAllValuesFrom(<s> <P>))")
    e = E.disj([E.quant('some', 'r', P), E.quant('some', 'r', Q)])
    assert e == E.quant('some', 'r', E.disj([P, Q]))
    # not merged: existentials in conjunctions, universals in disjunctions
    assert E.nodes[E.conj([E.quant('some', 'r', P), E.quant('some', 'r', Q)])][0] == 'and'
    assert E.nodes[E.disj([E.quant('all', 'r', P), E.quant('all', 'r', Q)])][0] == 'or'


def _universal_family(n):
    lines = ["SubClassOf(:A ObjectSomeValuesFrom(:r :X0))"]
    for i in range(n):
        for c in "PQ":
            lines.append(f"SubClassOf(:X{i} ObjectAllValuesFrom(:r ObjectIntersectionOf(:{c} :X{i + 1})))")
    lines.append(f"SubClassOf(:X{n} :B)")
    return "\n".join(lines)


def test_same_role_universals_give_linear_output():
    # X_i <= A r.(P n X_{i+1}), X_i <= A r.(Q n X_{i+1}): gm* had length 5*2^n - 2 + 1
    n = 20
    result = run(_universal_family(n), "http://e/A http://e/B http://e/P http://e/Q\nhttp://e/r\n")
    assert result.stats["gm_star"]["clauses"] == 1
    assert result.stats["gm_star"]["length"] == 3 * n + 3
    assert len(result.gm_star) < 10000


# --- D-Prop keeps propagated fillers as expressions (definer-elim-output#4) -------------------

def test_dprop_does_not_render_discarded_branches():
    # A <= E t.U, A <= E t.V u E r.X0, X_i <= E r.X_{i+1}, X_i <= E s.X_{i+1}, X_n <= P: the
    # filler of the X branch is a DAG of size O(n) but a string of size 2^n; the branch is
    # deleted after D-Prop (A <= E t.T subsumes it). Depth 24 used to exhaust 4 GB.
    n = 40
    lines = ["SubClassOf(:A ObjectSomeValuesFrom(:t :U))",
             "SubClassOf(:A ObjectUnionOf(ObjectSomeValuesFrom(:t :V) ObjectSomeValuesFrom(:r :X0)))"]
    for i in range(n):
        lines.append(f"SubClassOf(:X{i} ObjectSomeValuesFrom(:r :X{i + 1}))")
        lines.append(f"SubClassOf(:X{i} ObjectSomeValuesFrom(:s :X{i + 1}))")
    lines.append(f"SubClassOf(:X{n} :P)")
    start = time.time()
    result = run("\n".join(lines), "http://e/A http://e/P\nhttp://e/r http://e/s http://e/t\n", timeout=60)
    assert time.time() - start < 60
    assert axioms(result.gm_star) == ax("SubClassOf(<http://e/A> ObjectSomeValuesFrom(<http://e/t> owl:Thing))")


# --- dm traces only the written axioms (definer-elim-output#10, deductive-module#10) ----------

def test_dm_does_not_trace_discarded_output():
    alpha = "SubClassOf(:A ObjectSomeValuesFrom(:s ObjectIntersectionOf(:X ObjectSomeValuesFrom(:r :B))))"
    beta = "SubClassOf(:X ObjectSomeValuesFrom(:r :B))"
    gamma = "SubClassOf(:B ObjectSomeValuesFrom(:r :B))"
    result = run("\n".join([alpha, beta, gamma]), "http://e/A\nhttp://e/r http://e/s\n")
    assert axioms(result.deductive_module) == ax(
        "SubClassOf(<http://e/A> ObjectSomeValuesFrom(<http://e/s> ObjectIntersectionOf(<http://e/X> "
        "ObjectSomeValuesFrom(<http://e/r> <http://e/B>))))",
        "SubClassOf(<http://e/B> ObjectSomeValuesFrom(<http://e/r> <http://e/B>))")
