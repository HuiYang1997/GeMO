"""Regression tests for the second audit round (group alg1: subsumption, r-Rule / conD-Elim,
role isolation, pipeline order, deductive-module provenance).

Run with:  python -m pytest tests   (needs Java on the PATH)
"""
import os
import re
import time

from gemo import compute_general_module
from gemo.hypergraph_ont import canonical_axiom
from gemo.resolution import subH

P = "http://x.org/"


def axioms(text):
    return {canonical_axiom(line.strip()) for line in text.splitlines()
            if re.match(r"\s*(SubClassOf|EquivalentClasses|DisjointClasses)\(", line)}


def full(text):
    return re.sub(r"(?<!\w):(\w+)", lambda m: f"<{P}{m.group(1)}>", text)


def run(tmp_path, body, concepts, roles=(), **kw):
    ont, sig = tmp_path / "o.owl", tmp_path / "o.sig"
    ont.write_text(f"Prefix(:=<{P}>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n"
                   f"Ontology(<{P}o>\n{body}\n)\n")
    sig.write_text(" ".join(P + c for c in concepts) + "\n" + " ".join(P + r for r in roles) + "\n")
    result = compute_general_module(str(ont), str(sig), timeout=120, **kw)
    assert result.status == "ok", result.message
    return result


def graph(type='sub'):
    h = subH(type=type)
    h.horn_coding.add_iniitial("x")
    return h


def add(h, tail, head):
    h.add_hyperedge(set(tail), set(head))
    e = h.get_hyperedge_id(set(tail), set(head))
    h.horn_coding.add_iniitial(f"{h.type}:{e}")
    return e


def test_top_bottom_subsumes_everything_in_main_graph(tmp_path):
    # T <= bot subsumes A <= B in the main graph (Thm 4/5); dm keeps only what it needs
    result = run(tmp_path, "SubClassOf(owl:Thing :X)\nSubClassOf(:X owl:Nothing)\nSubClassOf(:A :B)", ["A", "B"])
    assert axioms(result.gm_star) == axioms("SubClassOf(owl:Thing owl:Nothing)")
    assert axioms(result.deductive_module) == axioms(full("SubClassOf(owl:Thing :X)\nSubClassOf(:X owl:Nothing)"))


def test_subsumer_policy_for_top_bottom():
    # main graph: T <= bot deletes everything (empty and non-empty tails)
    h = graph('sub')
    bot = add(h, {0}, {-1})
    add(h, {0}, {1})
    add(h, {2}, {3})
    h.deleteRedundantEdges()
    assert h.get_hyperedge_id_set() == {bot}
    # pre[r]: T <= bot neither deletes nor blocks any clause
    h = graph('pre[r1]')
    add(h, {0}, {-1})
    add(h, {0}, {1})
    add(h, {2}, {3})
    h.deleteRedundantEdges()
    assert len(h.get_hyperedge_id_set()) == 3
    assert h.find_subsumer({4}, {-1}) is None


def test_empty_tail_subsumption_is_not_cubic():
    h = graph('sub')
    n = 1500
    for i in range(1, n + 1):
        add(h, {0}, {i})
    add(h, {0}, {1, 2})          # subsumed by T <= 1
    add(h, {n + 1}, {1})         # subsumed by T <= 1
    add(h, {n + 1}, {n + 2})     # not subsumed
    start = time.monotonic()
    h.deleteRedundantEdges()
    assert time.monotonic() - start < 5
    assert len(h.get_hyperedge_id_set()) == n + 1
    assert not h.has_hyperedge({0}, {1, 2}) and not h.has_hyperedge({n + 1}, {1})


def _alternatives(n, head):
    ax = [f"SubClassOf(ObjectIntersectionOf(:A{i} ObjectUnionOf(:B{i} :C{i})) ObjectAllValuesFrom(:r :X{i}))"
          for i in range(n)]
    ax += ["SubClassOf(ObjectIntersectionOf(" + " ".join(f":X{i}" for i in range(n)) + ") owl:Nothing)",
           "SubClassOf(ObjectIntersectionOf(" + " ".join(f":A{i}" for i in range(n)) + ") owl:Nothing)"]
    return head + ax, [f"{c}{i}" for i in range(n) for c in "ABC"]


def test_role_rule_look_ahead(tmp_path):
    # r-Rule: 2^n incomparable partial conclusions, all completions subsumed by A0 n ... n An <= bot
    ax, sig = _alternatives(18, ["SubClassOf(:H ObjectSomeValuesFrom(:r :F))"])
    start = time.monotonic()
    result = run(tmp_path, "\n".join(ax), sig + ["H", "F"] + [f"X{i}" for i in range(18)])
    assert time.monotonic() - start < 30
    assert len(axioms(result.gm_star)) == 2


def test_conD_elim_look_ahead(tmp_path):
    # the same for conD-Elim (r in the signature)
    ax, sig = _alternatives(18, [])
    start = time.monotonic()
    result = run(tmp_path, "\n".join(ax), sig, ["r"])
    assert time.monotonic() - start < 30
    assert len(axioms(result.gm_star)) == 1


def test_role_isolation_prunes_unusable_conflicts(tmp_path):
    # 2^n conflicts D_X1/D_Y1 n ... n D_Xn/D_Yn <= bot, each with n existential-only definers
    n = 14
    ax = []
    for i in range(n):
        ax += [f"SubClassOf(:A ObjectSomeValuesFrom(:r :X{i}))", f"SubClassOf(:A ObjectSomeValuesFrom(:r :Y{i}))",
               f"SubClassOf(:X{i} :Z{i})", f"SubClassOf(:Y{i} :Z{i})"]
    ax += ["SubClassOf(ObjectIntersectionOf(" + " ".join(f":Z{i}" for i in range(n)) + ") owl:Nothing)"]
    start = time.monotonic()
    result = run(tmp_path, "\n".join(ax), ["A"])
    assert time.monotonic() - start < 30
    assert axioms(result.gm_star) == set()


def test_role_isolation_keeps_nested_conflicts(tmp_path):
    # the conflict D_1 n D_2 <= bot under r needs the conflict of the inner role s
    result = run(tmp_path, "SubClassOf(:A ObjectSomeValuesFrom(:r ObjectSomeValuesFrom(:s :B)))\n"
                           "SubClassOf(:A1 ObjectAllValuesFrom(:r ObjectAllValuesFrom(:s :C)))\n"
                           "SubClassOf(ObjectIntersectionOf(:B :C) owl:Nothing)", ["A", "A1"])
    assert axioms(result.gm_star) == axioms(full("SubClassOf(ObjectIntersectionOf(:A :A1) owl:Nothing)"))


def test_subsumption_before_definer_propagation(tmp_path, monkeypatch):
    # A <= bot (conD-Elim) subsumes the other branch: it is deleted before D-Prop expands it
    # (exponentially: T_i = Er.T_(i+1) n Es.T_(i+1))
    from gemo.pipeline import traversalH
    seen = []
    original = traversalH.D_prop

    def d_prop(self, *args, **kw):
        seen.append(len(self.definers_in_edges()))
        return original(self, *args, **kw)

    monkeypatch.setattr(traversalH, "D_prop", d_prop)
    n = 12
    ax = ["SubClassOf(:A ObjectSomeValuesFrom(:r :Z))", "SubClassOf(:Z owl:Nothing)",
          "SubClassOf(:A ObjectSomeValuesFrom(:r :X0))"]
    for i in range(n):
        ax += [f"SubClassOf(:X{i} ObjectSomeValuesFrom(:r :X{i + 1}))",
               f"SubClassOf(:X{i} ObjectSomeValuesFrom(:s :X{i + 1}))"]
    ax += [f"SubClassOf(:X{n} :P)"]
    result = run(tmp_path, "\n".join(ax), ["A", "P"], ["r", "s"])
    assert axioms(result.gm_star) == axioms(full("SubClassOf(:A owl:Nothing)"))
    assert seen and seen[0] == 0


def test_definers_left_counts_definers_in_clauses(tmp_path):
    result = run(tmp_path, "SubClassOf(:A ObjectIntersectionOf(ObjectSomeValuesFrom(:r :X) "
                           "ObjectSomeValuesFrom(:r :Y) ObjectSomeValuesFrom(:r :Z)))\n"
                           "SubClassOf(ObjectIntersectionOf(:A :X :Y) owl:Nothing)\n"
                           "SubClassOf(:Z owl:Nothing)", ["A"], ["r"])
    assert axioms(result.gm_star) == axioms(full("SubClassOf(:A owl:Nothing)"))
    assert result.stats["gm_star"]["definers_left"] == 0


def test_shared_definer_does_not_pull_unrelated_axioms(tmp_path):
    # P <= Er.X shares the definer of A <= Er.X; it is outside the STAR module and not needed
    body = ("SubClassOf(:A ObjectSomeValuesFrom(:r :X))\nSubClassOf(:P ObjectSomeValuesFrom(:r :X))\n"
            "SubClassOf(:A ObjectSomeValuesFrom(:r :W))\nSubClassOf(:W owl:Nothing)\n"
            "SubClassOf(:B ObjectSomeValuesFrom(:r :Z))\nSubClassOf(ObjectIntersectionOf(:X :Z) :C)")
    result = run(tmp_path, body, ["A", "B", "C"], ["r"])
    assert axioms(result.gm_star) == axioms(full(
        "SubClassOf(:A owl:Nothing)\nSubClassOf(:B ObjectSomeValuesFrom(:r owl:Thing))"))
    assert axioms(result.deductive_module) == axioms(full(
        "SubClassOf(:A ObjectSomeValuesFrom(:r :W))\nSubClassOf(:W owl:Nothing)\n"
        "SubClassOf(:B ObjectSomeValuesFrom(:r :Z))"))
