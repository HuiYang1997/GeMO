"""Regression tests for the second audit round (definer elimination and output, group alg2).

Run with:  python -m pytest tests   (needs Java on the PATH)
"""
import itertools
import json
import os
import random
import re
import tempfile

from gemo import compute_general_module
from gemo.hypergraph_ont import ExprTable, canonical_axiom

P = "Prefix(:=<http://e/>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\nOntology(\n"


def axioms(text):
    return [canonical_axiom(line.strip()) for line in text.splitlines()
            if re.match(r"\s*(SubClassOf|EquivalentClasses|DisjointClasses)\(", line)]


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


# --- factoring of C_D / D-Prop over subsets of clauses ---------------------------------------

def _evaluate(E, i, val):
    node = E.nodes[i]
    kind = node[0]
    if kind == 'top':
        return True
    if kind == 'bot':
        return False
    if kind == 'name':
        return val[node[1]]
    if kind == 'not':
        return not _evaluate(E, node[1], val)
    if kind == 'and':
        return all(_evaluate(E, c, val) for c in node[1])
    if kind == 'or':
        return any(_evaluate(E, c, val) for c in node[1])
    raise AssertionError(kind)


def test_factor_is_equivalent_and_deterministic():
    # propositional check: the factored expression is equivalent to the CNF it was built from
    rng = random.Random(7)
    atoms = [f"<a{i}>" for i in range(6)]
    for _ in range(300):
        E = ExprTable()
        lits = [E.name(a) for a in atoms] + [E.neg(E.name(a)) for a in atoms[:3]]
        clauses = [rng.sample(lits, rng.randint(1, 4)) for _ in range(rng.randint(0, 6))]
        f = E.factor(clauses)
        for bits in itertools.product([False, True], repeat=len(atoms)):
            val = dict(zip(atoms, bits))
            cnf = all(any(_evaluate(E, l, val) for l in c) for c in clauses)
            assert _evaluate(E, f, val) == cnf
        # same text for any order of the clauses and of their literals
        E2 = ExprTable()
        shuffled = [rng.sample(c, len(c)) for c in rng.sample(clauses, len(clauses))]
        shuffled = [[E2.parse(E.text(l)) for l in c] for c in shuffled]
        assert E2.text(E2.factor(shuffled)) == E.text(f)


def test_factor_subset_sharing_is_linear():
    # clauses {S}, {P, X}, {Q, X} with a large X: X is written once although S is not in the
    # other clauses (the first round only factored disjuncts common to all clauses)
    E = ExprTable()
    x = E.name("<X>")
    S, Pn, Q = E.name("<S>"), E.name("<P>"), E.name("<Q>")
    for _ in range(40):
        x = E.quant('some', 'r', E.factor([[S], [Pn, x], [Q, x]]))
    assert E.length[x] == 1 + 40 * 4
    assert E.text(E.factor([[S], [Pn, E.name("<X>")], [Q, E.name("<X>")]])) == \
        "(and (or (and <P> <Q>) <X>) <S>)"


def _nested(n, base, level):
    c = base
    for _ in range(n):
        c = level.format(c)
    return c


def test_linear_family_gm_and_gm_star_stay_linear():
    # C_0 = X, C_{i+1} = S n ((P n Q) u Er.C_i), A <= Er.C_n: gm* was 2^n large (depth 20:
    # 180 MB, 16 s, 3.9 GB of memory); D-Prop and C_D must factor the shared restriction
    n = 30
    c = _nested(n, ":X", "ObjectIntersectionOf(:S ObjectUnionOf(ObjectIntersectionOf(:P :Q) "
                         "ObjectSomeValuesFrom(:r {})))")
    result = run(f"SubClassOf(:A ObjectSomeValuesFrom(:r {c}))",
                 "http://e/A http://e/S http://e/P http://e/Q http://e/X\nhttp://e/r\n",
                 general_module=True)
    assert result.stats["gm_star"]["length"] == 2 + 1 + 4 * n
    assert len(result.gm_star) < 10000
    assert len(result.gm) < 1000000


def test_role_elimination_family_stays_linear():
    # role-isolation#5: after eliminating s, D_i has the clauses {Z}, {not P, Er.D}, {not Q, Er.D}
    n = 30
    c = _nested(n, ":B", "ObjectIntersectionOf(:Z ObjectUnionOf(ObjectSomeValuesFrom(:r {}) "
                         "ObjectSomeValuesFrom(:s :X)))")
    result = run(f"SubClassOf(:A ObjectSomeValuesFrom(:r {c}))\n"
                 "SubClassOf(:P ObjectAllValuesFrom(:s ObjectComplementOf(:X)))\n"
                 "SubClassOf(:Q ObjectAllValuesFrom(:s ObjectComplementOf(:X)))",
                 "http://e/A http://e/B http://e/Z http://e/P http://e/Q\nhttp://e/r\n")
    assert result.stats["gm_star"]["length"] < 10 * n
    assert len(result.gm_star) < 10000


# --- elimination order of the concept names ---------------------------------------------------

def test_tautology_aware_elimination_order():
    # A <= G u X1 u ... u Xn, Xi <= Pi, Xi <= Qi, G <= A u P1, G <= A u Q1, G <= A u P2: eliminating
    # the Xi first (fixed order by occurrence products) creates 2^n clauses that all become
    # tautologies when G is eliminated (n = 14 took more than 300 s); the module is empty
    n = 16
    xs = " ".join(f":X{i}" for i in range(1, n + 1))
    ax = [f"SubClassOf(:A ObjectUnionOf(:G {xs}))"]
    for i in range(1, n + 1):
        ax += [f"SubClassOf(:X{i} :P{i})", f"SubClassOf(:X{i} :Q{i})"]
    ax += ["SubClassOf(:G ObjectUnionOf(:A :P1))", "SubClassOf(:G ObjectUnionOf(:A :Q1))",
           "SubClassOf(:G ObjectUnionOf(:A :P2))"]
    sig = "http://e/A " + " ".join(f"http://e/P{i} http://e/Q{i}" for i in range(1, n + 1)) + "\n\n"
    result = run("\n".join(ax), sig, timeout=60)
    assert axioms(result.gm_star) == []
    assert result.time_seconds < 60


# --- output and statistics --------------------------------------------------------------------

def test_dprop_duplicate_restrictions_are_counted_once():
    # both fillers become owl:Thing: A <= Er.T, length 3 (was reported as 5)
    result = run("SubClassOf(:A ObjectUnionOf(ObjectSomeValuesFrom(:r :B) ObjectSomeValuesFrom(:r :C)))",
                 "http://e/A\nhttp://e/r\n")
    assert axioms(result.gm_star) == [canonical_axiom(
        "SubClassOf(<http://e/A> ObjectSomeValuesFrom(<http://e/r> owl:Thing))")]
    assert result.stats["gm_star"]["clauses"] == 1
    assert result.stats["gm_star"]["length"] == 3
    assert result.stats["gm_star"]["max_axiom_length"] == 3


def test_equal_axioms_after_substitution_are_written_once():
    # D_s and D_r both stand for B: D_s <= Er.D_r and D_r <= Er.D_r become the same axiom
    result = run("SubClassOf(:A ObjectSomeValuesFrom(:s :B))\nSubClassOf(:B ObjectSomeValuesFrom(:r :B))",
                 "http://e/A\nhttp://e/r http://e/s\n", general_module=True)
    expected = sorted([canonical_axiom("SubClassOf(<http://e/A> ObjectSomeValuesFrom(<http://e/s> <http://e/B>))"),
                       canonical_axiom("SubClassOf(<http://e/B> ObjectSomeValuesFrom(<http://e/r> <http://e/B>))")],
                      key=repr)
    for text, key in ((result.gm_star, "gm_star"), (result.gm, "gm")):
        assert sorted(axioms(text), key=repr) == expected
        assert result.stats[key]["clauses"] == 2
        assert result.stats[key]["length"] == 6


def test_syntactic_tautologies_are_not_written():
    # not D u X with D replaced by C_D = X n ... gave X SubClassOf X (and C_D SubClassOf S) in gm
    c = _nested(2, ":X", "ObjectIntersectionOf(:S ObjectUnionOf(ObjectIntersectionOf(:P :Q) "
                         "ObjectSomeValuesFrom(:r {})))")
    result = run(f"SubClassOf(:A ObjectSomeValuesFrom(:r {c}))",
                 "http://e/A http://e/S http://e/P http://e/Q http://e/X\nhttp://e/r\n",
                 general_module=True)
    for text in (result.gm, result.gm_star):
        assert not re.search(r"^SubClassOf\((\S+) \1\)$", text, re.M)
        assert not re.search(r"<http://e/S>\) <http://e/S>\)", text)
    # (audit round 5, def#11: the factored defining clauses, e.g. ((P n Q) u R) <= P u R, are
    # tautologies too; only the input axiom is left, it was 5)
    assert result.stats["gm"]["clauses"] == 1


def test_output_order_does_not_depend_on_hash_seed():
    import subprocess
    import sys
    code = ("import sys; sys.path.insert(0, 'tests'); from test_regressions_alg2 import run, _nested\n"
            "c = _nested(3, ':X', 'ObjectIntersectionOf(:S ObjectUnionOf(ObjectIntersectionOf(:P :Q) "
            "ObjectSomeValuesFrom(:r {})))')\n"
            "r = run(f'SubClassOf(:A ObjectSomeValuesFrom(:r {c}))\\nSubClassOf(:A :B)\\nSubClassOf(:B :C)', "
            "'http://e/A http://e/B http://e/C http://e/S http://e/P http://e/Q http://e/X\\nhttp://e/r\\n', "
            "general_module=True)\n"
            "sys.stdout.write(r.gm + r.gm_star)\n")
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    outs = {subprocess.run([sys.executable, "-c", code], cwd=root, check=True, stdout=subprocess.PIPE,
                           env=dict(os.environ, PYTHONHASHSEED=str(seed))).stdout
            for seed in (1, 2, 3)}
    assert len(outs) == 1
