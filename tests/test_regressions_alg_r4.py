"""Regression tests for the fourth audit round (group alg: role isolation, concept and role
elimination, definer elimination, output).

Run with:  python -m pytest tests   (needs Java on the PATH)
"""
import itertools
import re
import time

from gemo import compute_general_module
from gemo.hypergraph_ont import ExprTable, canonical_axiom
from gemo.resolution import subH

P = "http://x.org/"


def axioms(text):
    return {canonical_axiom(line.strip()) for line in text.splitlines()
            if re.match(r"\s*(SubClassOf|EquivalentClasses|DisjointClasses)\(", line)}


def full(text):
    return re.sub(r"(?<!\w):(\w+)", lambda m: f"<{P}{m.group(1)}>", text)


def write(tmp_path, body, concepts, roles=(), name="o"):
    ont, sig = tmp_path / f"{name}.owl", tmp_path / f"{name}.sig"
    ont.write_text(f"Prefix(:=<{P}>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n"
                   f"Ontology(<{P}o>\n{body}\n)\n")
    sig.write_text(" ".join(P + c for c in concepts) + "\n" + " ".join(P + r for r in roles) + "\n")
    return ont, sig


def run(tmp_path, body, concepts, roles=(), **kw):
    ont, sig = write(tmp_path, body, concepts, roles)
    start = time.monotonic()
    result = compute_general_module(str(ont), str(sig), timeout=120, **kw)
    assert result.status == "ok", result.message
    result.seconds = time.monotonic() - start
    return result


def n_axioms(text):
    return sum(1 for line in text.splitlines() if line.startswith("SubClassOf"))


BOTTOM = {canonical_axiom("SubClassOf(owl:Thing owl:Nothing)")}


# --- item 1 (role-isolation#1): a role-isolation graph proving top <= bot ----------------------

def _ri1_body():
    def univ(role, name):
        return " ".join(f"ObjectAllValuesFrom(:{role} :{name}{i}{j})" for i in range(1, 4) for j in range(1, 5))
    b = [f"SubClassOf(owl:Thing ObjectSomeValuesFrom(:r ObjectIntersectionOf(:X {univ('r', 'L')})))",
         f"SubClassOf(owl:Thing ObjectSomeValuesFrom(:s ObjectIntersectionOf(:Y {univ('s', 'M')})))"]
    for i in range(1, 4):
        b.append(f"SubClassOf(ObjectUnionOf(:Y " + " ".join(f":M{i}{j}" for j in range(1, 5))
                 + f") ObjectAllValuesFrom(:r :U{i}))")
        b.append(f"SubClassOf(ObjectUnionOf(:X " + " ".join(f":L{i}{j}" for j in range(1, 5))
                 + f") ObjectAllValuesFrom(:s :V{i}))")
    b += ["SubClassOf(ObjectIntersectionOf(:X :U1 :U2 :U3) owl:Nothing)",
          "SubClassOf(ObjectIntersectionOf(:Y :V1 :V2 :V3) owl:Nothing)",
          "SubClassOf(:A ObjectSomeValuesFrom(:r ObjectSomeValuesFrom(:s :Y)))",
          "SubClassOf(:A ObjectSomeValuesFrom(:s ObjectSomeValuesFrom(:r :X)))"]
    return "\n".join(b)


def _check_inconsistent(tmp_path, result):
    assert axioms(result.gm_star) == BOTTOM
    assert axioms(result.gm) == BOTTOM
    # dm entails top <= bot: GeMo on dm (empty signature) proves it
    dm = tmp_path / "dm.owl"
    dm.write_text(result.deductive_module)
    sig = tmp_path / "empty.sig"
    sig.write_text("\n\n")
    again = compute_general_module(str(dm), str(sig), timeout=120)
    assert again.status == "ok"
    assert axioms(again.gm_star) == BOTTOM


def test_role_isolation_contradiction_exported(tmp_path):
    # O is inconsistent; pre[r] and pre[s] each derive top <= bot (after a singleton conflict
    # of the other role deleted the pending conflicts), which was not exported: gm* was A <= bot
    result = run(tmp_path, _ri1_body(), ["A"], general_module=True)
    _check_inconsistent(tmp_path, result)


def test_role_isolation_contradiction_exported_without_intermediate_deletion(tmp_path, monkeypatch):
    monkeypatch.setattr(subH, "R_RES_SUBSUMPTION_MIN", 10 ** 9)
    result = run(tmp_path, _ri1_body(), ["A"], general_module=True)
    _check_inconsistent(tmp_path, result)


def test_role_isolation_stops_at_contradiction():
    from gemo.resolution import Contradiction
    h = subH(type='pre[r]')
    h.horn_coding.add_iniitial("x")
    try:
        h.add_derived_clause({0}, {-1}, ["x"])
        raise AssertionError("no Contradiction")
    except Contradiction:
        pass
    assert h.has_hyperedge({0}, {-1})


# --- item 2 (role-isolation#2, #3, #4, definer-elim-output#6) --------------------------------

def test_singleton_conflict_with_unconditional_universal(tmp_path):
    # T <= A s.U, U <= bot: every s-successor is impossible; the 2^n choices of E s.Y_i / E s.Z_i
    # are not built
    n = 16
    body = ["SubClassOf(:A ObjectSomeValuesFrom(:r ObjectUnionOf(" + " ".join(f":X{i}" for i in range(n)) + ")))"]
    for i in range(n):
        body += [f"SubClassOf(:X{i} ObjectSomeValuesFrom(:s :Y{i}))", f"SubClassOf(:X{i} ObjectSomeValuesFrom(:s :Z{i}))"]
    body += ["SubClassOf(owl:Thing ObjectAllValuesFrom(:s :U))", "SubClassOf(:U owl:Nothing)"]
    result = run(tmp_path, "\n".join(body), ["A"])
    assert axioms(result.gm_star) == axioms(full("SubClassOf(:A owl:Nothing)"))
    assert result.seconds < 30


def test_nested_same_role_conflicts_pruned(tmp_path):
    # the inner literals under r are not in cl_Sigma(O): their 2^n conflicts are useless
    n = 14
    body = ["SubClassOf(:A ObjectSomeValuesFrom(:r ObjectSomeValuesFrom(:r :W)))",
            "SubClassOf(:B ObjectSomeValuesFrom(:r ObjectIntersectionOf(" + " ".join(
                f"ObjectAllValuesFrom(:r :X{i}) ObjectAllValuesFrom(:r :Y{i})" for i in range(n)) + ")))"]
    for i in range(n):
        body += [f"SubClassOf(:X{i} :Z{i})", f"SubClassOf(:Y{i} :Z{i})"]
    body.append("SubClassOf(ObjectIntersectionOf(:W " + " ".join(f":Z{i}" for i in range(n)) + ") owl:Nothing)")
    result = run(tmp_path, "\n".join(body), ["A", "B"])
    assert axioms(result.gm_star) == set()
    assert result.seconds < 30


def test_pairwise_support_blocks_incompatible_positions(tmp_path):
    # every conD-Elim conclusion contains some U_i and some V_j, blocked by U_i n V_j <= bot;
    # the 2^n partial conclusions of the B_i / C_i positions are not built
    n = 16
    body = [f"SubClassOf(ObjectUnionOf(:B{i} :C{i}) ObjectAllValuesFrom(:r :X{i}))" for i in range(n)]
    body += ["SubClassOf(ObjectUnionOf(:U1 :U2 :U3) ObjectAllValuesFrom(:r :Y))",
             "SubClassOf(ObjectUnionOf(:V1 :V2 :V3) ObjectAllValuesFrom(:r :Z))",
             "SubClassOf(ObjectIntersectionOf(" + " ".join(f":X{i}" for i in range(n)) + " :Y :Z) owl:Nothing)",
             "SubClassOf(ObjectIntersectionOf(ObjectUnionOf(:U1 :U2 :U3) ObjectUnionOf(:V1 :V2 :V3)) owl:Nothing)"]
    sig = [f"B{i}" for i in range(n)] + [f"C{i}" for i in range(n)] + ["U1", "U2", "U3", "V1", "V2", "V3"]
    result = run(tmp_path, "\n".join(body), sig, ["r"])
    expected = {canonical_axiom(full(f"SubClassOf(ObjectIntersectionOf(:U{i} :V{j}) owl:Nothing)"))
                for i in range(1, 4) for j in range(1, 4)}
    assert axioms(result.gm_star) == expected
    assert result.seconds < 30


def test_pairwise_support_unit():
    h = subH()
    calls = []

    def hopeless(t, hd):
        calls.append(1)
        return {"u1", "v1"} <= hd or {"u1", "v2"} <= hd or {"u2", "v1"} <= hd or {"u2", "v2"} <= hd

    alts = [[("e1", frozenset(), frozenset({"b"})), ("e2", frozenset(), frozenset({"c"}))],
            [("e3", frozenset(), frozenset({"u1"})), ("e4", frozenset(), frozenset({"u2"}))],
            [("e5", frozenset(), frozenset({"v1"})), ("e6", frozenset(), frozenset({"v2"}))]]
    assert h._pairwise_support(alts, set(), set(), hopeless, set(), [1000]) is None
    # two positions: left to the construction of the conclusions
    assert h._pairwise_support(alts[1:], set(), set(), hopeless, set(), [1000]) == 0


# --- item 6 (role-isolation#5, #6, definer-elim-output#10) -----------------------------------

def test_backward_subsumption_equal_size_batches():
    # 2^k incomparable clauses of equal size sharing literals, then one subsumed clause
    k = 12
    h = subH()
    h.horn_coding.add_iniitial("x")
    for head in [set(ch) for ch in itertools.product(*[(2 * i + 1, 2 * i + 2) for i in range(k)])] \
            + [set(range(1, 2 * k, 2)) | {999}]:
        h.add_hyperedge({1000}, head)
        h.horn_coding.add_iniitial(f"sub:{h.get_hyperedge_id({1000}, head)}")
    start = time.monotonic()
    h.deleteRedundantEdges(time_budget=60)
    assert time.monotonic() - start < 10
    assert len(h.get_hyperedge_id_set()) == 2 ** k
    assert not h.has_hyperedge({1000}, set(range(1, 2 * k, 2)) | {999})


def test_partial_conclusions_of_one_position(tmp_path):
    n = 3000
    body = ["SubClassOf(ObjectUnionOf(" + " ".join(f":P{i}" for i in range(n)) + ") ObjectSomeValuesFrom(:r :X))",
            "SubClassOf(:X owl:Nothing)"]
    result = run(tmp_path, "\n".join(body), [f"P{i}" for i in range(n)], deductive_module=False)
    assert n_axioms(result.gm_star) == n
    assert result.seconds < 60


# --- items 3, 4, 5 (definer-elim-output#1, #2, #3, #8, #9, #11, deductive-module#4) ------------

def test_junction_merges_memoised(tmp_path):
    n = 26
    body = ["SubClassOf(:A ObjectSomeValuesFrom(:t :P))",
            "SubClassOf(:A ObjectUnionOf(ObjectSomeValuesFrom(:t :V) ObjectSomeValuesFrom(:s :Z)))",
            "SubClassOf(:V :P)", "SubClassOf(:Z ObjectAllValuesFrom(:t :X0))", "SubClassOf(:Z ObjectAllValuesFrom(:t :Y0))"]
    for i in range(n):
        nx, ny = (f":X{i + 1}", f":Y{i + 1}") if i < n - 1 else (":P", ":Q")
        body.append(f"SubClassOf(:X{i} ObjectIntersectionOf(ObjectAllValuesFrom(:r {nx}) ObjectAllValuesFrom(:s {nx})))")
        body.append(f"SubClassOf(:Y{i} ObjectIntersectionOf(ObjectAllValuesFrom(:r {ny}) ObjectAllValuesFrom(:s {ny})))")
    result = run(tmp_path, "\n".join(body), ["A", "P", "Q"], ["r", "s", "t"])
    assert axioms(result.gm_star) == axioms(full("SubClassOf(:A ObjectSomeValuesFrom(:t :P))"))
    assert result.seconds < 30


def test_output_subsumption_after_merging(tmp_path):
    n = 12
    body = ["SubClassOf(:A ObjectSomeValuesFrom(:r ObjectUnionOf(:P :Q)))",
            "SubClassOf(:A ObjectUnionOf(ObjectSomeValuesFrom(:r :P) :H ObjectSomeValuesFrom(:s :Z0)))",
            "SubClassOf(:H ObjectSomeValuesFrom(:r :Q))"]
    for i in range(n):
        body += [f"SubClassOf(:Z{i} ObjectSomeValuesFrom(:r :Z{i + 1}))", f"SubClassOf(:Z{i} ObjectSomeValuesFrom(:s :Z{i + 1}))"]
    body.append(f"SubClassOf(:Z{n} :B)")
    result = run(tmp_path, "\n".join(body), ["A", "B", "P", "Q"], ["r", "s"])
    assert axioms(result.gm_star) == axioms(full("SubClassOf(:A ObjectSomeValuesFrom(:r ObjectUnionOf(:P :Q)))"))
    assert n_axioms(result.deductive_module) == 1


def test_unreachable_definer_cycle_deleted(tmp_path):
    n = 12
    body = ["SubClassOf(:A owl:Nothing)", "SubClassOf(:A ObjectSomeValuesFrom(:r :Y))",
            "SubClassOf(:Y ObjectSomeValuesFrom(:r :Y))", "SubClassOf(:Y ObjectSomeValuesFrom(:r :Z0))"]
    for i in range(n):
        body += [f"SubClassOf(:Z{i} ObjectSomeValuesFrom(:r :Z{i + 1}))", f"SubClassOf(:Z{i} ObjectSomeValuesFrom(:s :Z{i + 1}))"]
    body.append(f"SubClassOf(:Z{n} :B)")
    result = run(tmp_path, "\n".join(body), ["A", "B"], ["r", "s"], general_module=True)
    assert axioms(result.gm_star) == axioms(full("SubClassOf(:A owl:Nothing)"))
    assert axioms(result.gm) == axioms(full("SubClassOf(:A owl:Nothing)"))
    assert n_axioms(result.deductive_module) == 1


def test_universal_merge_factors_shared_disjunctive_filler(tmp_path):
    n = 16
    body = ["SubClassOf(:A ObjectSomeValuesFrom(:t :X0))"]
    for i in range(n):
        body += [f"SubClassOf(:X{i} ObjectAllValuesFrom(:r ObjectUnionOf(:P :X{i + 1})))",
                 f"SubClassOf(:X{i} ObjectAllValuesFrom(:r ObjectUnionOf(:Q :X{i + 1})))"]
    body.append(f"SubClassOf(:X{n} :B)")
    result = run(tmp_path, "\n".join(body), ["A", "B", "P", "Q"], ["r", "t"])
    assert n_axioms(result.gm_star) == 1
    assert len(result.gm_star) < 400 * n   # linear, was 4 * 2^n


def test_factor_existential_dual():
    E = ExprTable()
    P, Q, B = E.name('<P>'), E.name('<Q>'), E.name('<B>')
    T = B
    for _ in range(300):
        T = E.disj([E.quant('some', 'r', E.conj([P, T])), E.quant('some', 'r', E.conj([Q, T]))])
    assert E.length[T] == 3 * 300 + 1   # E r.((P u Q) n T) at every level


def test_ofn_streams_chain():
    E = ExprTable()
    C = E.name('<B>')
    n = 20000
    for _ in range(n):
        C = E.quant('some', 'r', C)
    text = E.ofn(C)
    assert text.count("ObjectSomeValuesFrom") == n
    assert len(E._ofn) < 200   # only the small subexpressions are cached


def test_mixed_polarity_tautology(tmp_path):
    result = run(tmp_path, "SubClassOf(:A ObjectSomeValuesFrom(:r ObjectUnionOf(:P ObjectComplementOf(:Q))))",
                 ["A", "P", "Q"], ["r"], general_module=True)
    assert n_axioms(result.gm) == 1
    E = ExprTable()
    P, Q, R = E.name('<P>'), E.name('<Q>'), E.name('<R>')
    assert E.is_tautology(E.conj([E.disj([P, E.neg(Q)]), Q]), P)
    assert not E.is_tautology(E.disj([P, E.neg(Q)]), P)
    # dual: P <= (P n Q) u not Q
    assert E.is_tautology(P, E.disj([E.conj([P, Q]), E.neg(Q)]))
    assert not E.is_tautology(P, E.disj([E.conj([P, Q]), R]))


# --- item 6 (definer-elim-output#4, deductive-module#5) ----------------------------------------

def test_derived_subsumer_prunes_dead_definers(tmp_path):
    n = 16
    body = ["SubClassOf(:A :G)", "SubClassOf(:G owl:Nothing)"]
    for i in range(n):
        body += [f"SubClassOf(:A ObjectSomeValuesFrom(:r :Z{i}))", f"SubClassOf(:A ObjectSomeValuesFrom(:s :Z{i}))"]
    body.append("SubClassOf(ObjectIntersectionOf(" + " ".join(f":Z{i}" for i in range(n)) + ") owl:Nothing)")
    result = run(tmp_path, "\n".join(body), ["A"], ["r", "s"])
    assert axioms(result.gm_star) == axioms(full("SubClassOf(:A owl:Nothing)"))
    assert n_axioms(result.deductive_module) == 2
    assert result.seconds < 30


def test_d_prop_shares_premise_atom():
    from gemo.resolution import subH as H
    h = H()
    h.horn_coding.add_iniitial("x")
    for k in range(3):
        h.horn_coding.add_inferences(["x"], f"sub:c{k}")
    h.horn_coding.add_inferences(["x"], "sub:p")
    before = sum(len(s) for v in h.horn_coding.clauses.values() for s in v)
    # D-Prop records the clauses of D once (an atom), then one inference per parent
    h.D2CD.exprs  # the table exists
    h.sig_r = set()
    h.D_prop_one_D("D9", "owl:Thing", ["sub:c0", "sub:c1", "sub:c2"])
    atoms = [a for a in h.horn_coding.clauses if a.startswith("sub:prop")]
    assert len(atoms) == 1
    assert h.horn_coding.clauses[atoms[0]] == {frozenset(["sub:c0", "sub:c1", "sub:c2"])}
    assert sum(len(s) for v in h.horn_coding.clauses.values() for s in v) == before + 3


# --- item 7 (role-isolation#7): role elimination by Davis-Putnam over the role literals --------

def test_role_elimination_without_subsets(tmp_path):
    # A <= E r.X_1 u ... u E r.X_n, B_i <= A r.(not X_i): the r-Rule closure built the subsets of
    # the disjuncts; the elimination of the role literals needs 2n steps
    n = 40
    body = ["SubClassOf(:A ObjectUnionOf(" + " ".join(f"ObjectSomeValuesFrom(:r :X{i})" for i in range(n)) + "))"]
    body += [f"SubClassOf(:B{i} ObjectAllValuesFrom(:r ObjectComplementOf(:X{i})))" for i in range(n)]
    result = run(tmp_path, "\n".join(body), ["A"] + [f"B{i}" for i in range(n)])
    expected = "SubClassOf(ObjectIntersectionOf(:A " + " ".join(f":B{i}" for i in range(n)) + ") owl:Nothing)"
    assert axioms(result.gm_star) == axioms(full(expected))
    assert n_axioms(result.deductive_module) == n + 1
    assert result.seconds < 30


def test_role_elimination_look_ahead(tmp_path):
    # the constraint of the conflict D_X0 n ... n D_Xn (with E r.F) leads only to clauses
    # subsumed by A0 n ... n An <= bot (doomed): not expanded into 2^n clauses
    n = 18
    body = [f"SubClassOf(ObjectIntersectionOf(:A{i} ObjectUnionOf(:B{i} :C{i})) ObjectAllValuesFrom(:r :X{i}))"
            for i in range(n)]
    body += ["SubClassOf(ObjectIntersectionOf(" + " ".join(f":X{i}" for i in range(n)) + ") owl:Nothing)",
             "SubClassOf(ObjectIntersectionOf(" + " ".join(f":A{i}" for i in range(n)) + ") owl:Nothing)",
             "SubClassOf(:H ObjectSomeValuesFrom(:r :F))"]
    sig = [f"{c}{i}" for i in range(n) for c in "ABC"] + ["H", "F"]
    result = run(tmp_path, "\n".join(body), sig)
    expected = "SubClassOf(ObjectIntersectionOf(" + " ".join(f":A{i}" for i in range(n)) + ") owl:Nothing)"
    assert axioms(result.gm_star) == axioms(full(expected))
    assert result.seconds < 30
