"""Regression tests for the third audit round (group alg: concept and role elimination,
role isolation, subsumption, preprocessing).

Run with:  python -m pytest tests   (needs Java on the PATH)
"""
import re
import time

from gemo import compute_general_module
from gemo.hypergraph_ont import Hypergraph_ont, canonical_axiom
from gemo.resolution import subH
from gemo.resolution_over_hypergraph import resolution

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
    start = time.monotonic()
    result = compute_general_module(str(ont), str(sig), timeout=120, **kw)
    assert result.status == "ok", result.message
    result.seconds = time.monotonic() - start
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


def clauses(h):
    return {(frozenset(h.get_hyperedge_tail(e)), frozenset(h.get_hyperedge_head(e)))
            for e in h.get_hyperedge_id_set()}


def E(r, D):
    return frozenset(['E', r, D])


def A(r, D):
    return frozenset(['A', r, D])


# --- item 1: simplify before the concept elimination of the main graph ----------------------

def test_unreferenced_definers_deleted_before_concept_elimination(tmp_path):
    # A <= bot subsumes the existential axioms; their definers become unreferenced, so the
    # 2^n combinations of Z_1 n ... n Z_n <= bot over the r and s definers are never built
    n = 14
    body = "SubClassOf(:A owl:Nothing)\n" + "\n".join(
        f"SubClassOf(:A ObjectSomeValuesFrom(:r :Z{i}))\nSubClassOf(:A ObjectSomeValuesFrom(:s :Z{i}))"
        for i in range(1, n + 1))
    body += "\nSubClassOf(ObjectIntersectionOf(" + " ".join(f":Z{i}" for i in range(1, n + 1)) + ") owl:Nothing)"
    result = run(tmp_path, body, ["A"], ["r", "s"], general_module=True)
    assert axioms(result.gm_star) == axioms(full("SubClassOf(:A owl:Nothing)"))
    assert axioms(result.gm) == axioms(full("SubClassOf(:A owl:Nothing)"))
    assert result.seconds < 30


# --- items 2, 3: elimination cost --------------------------------------------------------------

def test_elimination_cost_ignores_subsumed_resolvents():
    # A <= G u X1 u X2, X_i <= P_i n Q_i, G <= B n C n D, A <= B n C n D: the three resolvents
    # on G are subsumed by A <= B, A <= C, A <= D, so G costs 0 and is eliminated first
    h = graph()
    A_, G, B, C, D, X1, X2, P1, Q1, P2, Q2 = range(1, 12)
    add(h, {A_}, {G, X1, X2})
    for x, p, q in ((X1, P1, Q1), (X2, P2, Q2)):
        add(h, {x}, {p})
        add(h, {x}, {q})
    for b in (B, C, D):
        add(h, {G}, {b})
        add(h, {A_}, {b})
    assert h.elimination_cost(G) == 0
    assert h.elimination_cost(X1) == 2


def test_dynamic_order_with_subsumed_resolvents(tmp_path):
    n = 16
    body = "SubClassOf(:A ObjectUnionOf(:G " + " ".join(f":X{i}" for i in range(1, n + 1)) + "))\n"
    body += "\n".join(f"SubClassOf(:X{i} ObjectIntersectionOf(:P{i} :Q{i}))" for i in range(1, n + 1))
    body += "\nSubClassOf(:G ObjectIntersectionOf(:B :C :D))\nSubClassOf(:A ObjectIntersectionOf(:B :C :D))"
    sig = ["A", "B", "C", "D"] + [f"P{i}" for i in range(1, n + 1)] + [f"Q{i}" for i in range(1, n + 1)]
    result = run(tmp_path, body, sig, deductive_module=True)
    assert axioms(result.gm_star) == axioms(full("SubClassOf(:A :B)\nSubClassOf(:A :C)\nSubClassOf(:A :D)"))
    assert axioms(result.deductive_module) == axioms(full("SubClassOf(:A ObjectIntersectionOf(:B :C :D))"))
    assert result.seconds < 30


def test_wide_conflict_elimination_is_not_cubic():
    # D_i <= X_i and X_1 n ... n X_n <= bot: every X_i has one clause on each side
    h = graph('pre[r1]')
    n = 1500
    for i in range(1, n + 1):
        add(h, {f"D{i}"}, {i})
    add(h, set(range(1, n + 1)), {-1})
    calls = []
    orig = h.elimination_cost
    h.elimination_cost = lambda a: calls.append(a) or orig(a)
    start = time.monotonic()
    h.eliminate_names(list(range(1, n + 1)))
    assert time.monotonic() - start < 20
    assert clauses(h) == {(frozenset(f"D{i}" for i in range(1, n + 1)), frozenset({-1}))}
    assert len(calls) <= n * n // 2 + n


# --- items 4, 5: r-Rule look-ahead -------------------------------------------------------------

def counting(h):
    calls = []
    orig = h.find_subsumer
    h.find_subsumer = lambda t, hd: calls.append(1) or orig(t, hd)
    return calls


def test_look_ahead_alternatives_blocked_by_different_subsumers():
    # conflict not D_Y u not D_X1 u ... u not D_Xn; premise A <= E r.D_Y; positions j:
    # B_j <= A r.D_Xj, C_j <= A r.D_Xj; A n B_1 <= bot, A n C_1 <= bot block position 1
    h = graph()
    n = 20
    A_ = 1
    add(h, {A_}, {E('r1', 'D0')})
    for j in range(1, n + 1):
        add(h, {10 * j}, {A('r1', f"D{j}")})
        add(h, {10 * j + 1}, {A('r1', f"D{j}")})
    add(h, {A_, 10 * n}, {-1})
    add(h, {A_, 10 * n + 1}, {-1})
    neg = add(h, {f"D{j}" for j in range(0, n + 1)}, {-1})
    calls = counting(h)
    nodes = [E('r1', 'D0')] + [A('r1', f"D{j}") for j in range(1, n + 1)]
    assert h.apply_role_rule(nodes, neg) == set()
    assert len(calls) < 200


def test_look_ahead_implication_chain():
    # not P_0 n P_n <= E r.F and (B_i u C_i) n (P_{i-1} u not P_i) <= A r.X_i: every
    # conclusion is a tautology (P_0 -> P_1 -> ... -> P_n against not P_0, P_n)
    h = graph()
    n = 20
    Pn = lambda i: 100 + i
    add(h, {Pn(n)}, {Pn(0), E('r1', 'D0')})
    for i in range(1, n + 1):
        for g in (200 + i, 300 + i):
            add(h, {g, Pn(i - 1)}, {A('r1', f"D{i}")})
            add(h, {g}, {Pn(i), A('r1', f"D{i}")})
    neg = add(h, {f"D{i}" for i in range(1, n + 1)}, {-1})
    calls = counting(h)
    nodes = [E('r1', 'D0')] + [A('r1', f"D{i}") for i in range(1, n + 1)]
    # (pattern (b): any E r.X with the universal positions)
    assert h.apply_role_rule(nodes, neg) == set()
    assert len(calls) < 500


def test_look_ahead_single_alternatives_folded():
    # one alternative per position: one conclusion, no product
    h = graph()
    n = 3000
    add(h, {1}, {E('r1', 'D0')})
    for i in range(1, n + 1):
        add(h, {10 + i}, {A('r1', f"D{i}")})
    neg = add(h, {f"D{i}" for i in range(1, n + 1)}, {-1})
    nodes = [E('r1', 'D0')] + [A('r1', f"D{i}") for i in range(1, n + 1)]
    new = h.apply_role_rule(nodes, neg)
    assert len(new) == 1
    (e,) = new
    assert set(h.get_hyperedge_tail(e)) == {1} | {10 + i for i in range(1, n + 1)}


def test_op1_blocked_positions(tmp_path):
    n = 16
    body = []
    for i in range(1, n + 1):
        body += [f"SubClassOf(:A{i} ObjectSomeValuesFrom(:r :Y{i}))",
                 f"SubClassOf(ObjectUnionOf(:B{i} :C{i}) ObjectAllValuesFrom(:r :X{i}))",
                 f"SubClassOf(:Y{i} :Z)",
                 f"SubClassOf(ObjectIntersectionOf(:A{i} :B{i}) owl:Nothing)",
                 f"SubClassOf(ObjectIntersectionOf(:A{i} :C{i}) owl:Nothing)"]
    body.append("SubClassOf(ObjectIntersectionOf(:Z " + " ".join(f":X{i}" for i in range(1, n + 1)) + ") owl:Nothing)")
    sig = [f"{x}{i}" for x in "ABC" for i in range(1, n + 1)]
    result = run(tmp_path, "\n".join(body), sig, ["r"])
    assert result.seconds < 30
    # no conD-Elim conclusion: the A_i incompatibilities and A_i <= E r.T
    expected = "\n".join(f"SubClassOf(ObjectIntersectionOf(:A{i} :B{i}) owl:Nothing)\n"
                         f"SubClassOf(ObjectIntersectionOf(:A{i} :C{i}) owl:Nothing)\n"
                         f"SubClassOf(:A{i} ObjectSomeValuesFrom(:r owl:Thing))" for i in range(1, n + 1))
    assert axioms(result.gm_star) == axioms(full(expected))


# --- item 6: roles with universal literals only in cl_Sigma -----------------------------------

def test_no_conflicts_for_roles_without_existential_literal(tmp_path, monkeypatch):
    n = 14
    alls = " ".join(f"ObjectAllValuesFrom(:s :X{i}) ObjectAllValuesFrom(:s :Y{i})" for i in range(1, n + 1))
    body = ["SubClassOf(:A ObjectSomeValuesFrom(:r ObjectSomeValuesFrom(:s :W)))",
            f"SubClassOf(:B ObjectIntersectionOf({alls}))",
            "SubClassOf(ObjectIntersectionOf(" + " ".join(f":Z{i}" for i in range(1, n + 1)) + ") owl:Nothing)"]
    body += [f"SubClassOf(:X{i} :Z{i})\nSubClassOf(:Y{i} :Z{i})" for i in range(1, n + 1)]
    roles_done = []
    orig = resolution.extract_Dr
    monkeypatch.setattr(resolution, "extract_Dr",
                        lambda self, r, *a: roles_done.append(self.role_name(r)) or orig(self, r, *a))
    result = run(tmp_path, "\n".join(body), ["A", "B"])
    assert axioms(result.gm_star) == set()
    assert roles_done == [P + "r"]
    assert result.seconds < 30


# --- item 7: incremental r_Res ------------------------------------------------------------------

def test_single_role_chain_is_fast(tmp_path):
    n = 1500
    body = "\n".join(f"SubClassOf(:A{i} ObjectSomeValuesFrom(:r :A{i + 1}))" for i in range(n))
    body += f"\nSubClassOf(:A{n} owl:Nothing)"
    result = run(tmp_path, body, ["A0"], deductive_module=True)
    assert axioms(result.gm_star) == axioms(full("SubClassOf(:A0 owl:Nothing)"))
    assert len(axioms(result.deductive_module)) == n + 1
    assert result.seconds < 40


def test_r_res_reactivates_processed_conflicts():
    # K = not D1 u not D2 needs Y <= E r.D1 and a premise with A r.D2; the premise X <= A r.D2
    # is derived only later (from not D3 and X <= E s.D3 u A r.D2), after K was processed
    h = graph()
    h.r_appeared = {'r1', 'r2'}
    X, Y = 1, 2
    K = add(h, {'D1', 'D2'}, {-1})
    add(h, {Y}, {E('r1', 'D1')})
    add(h, {X}, {E('r2', 'D3'), A('r1', 'D2')})
    add(h, {'D3'}, {-1})
    turns = []
    orig = h.r_Res_one_turn
    h.r_Res_one_turn = lambda e, roles=None: turns.append(e) or orig(e, roles)
    h.r_Res()
    assert (frozenset({X}), frozenset({A('r1', 'D2')})) in clauses(h)
    assert (frozenset({X, Y}), frozenset({-1})) in clauses(h)
    assert h.has_hyperedge_id(K)
    # K is processed first, and again once X <= A r1.D2 has been derived
    assert turns[0] == K and turns.count(K) == 2


def test_delete_redundant_conjunct_minimal_sets():
    r = resolution.__new__(resolution)
    sets = [frozenset({f"D{i}"}) for i in range(5000)] + [frozenset({"D1", "D2"}), frozenset({"Dx", "Dy"}),
                                                           frozenset({"Dx", "Dy", "Dz"})]
    r.result_conjunctD = set(sets)
    start = time.monotonic()
    r.delete_redundant_conjunct()
    assert time.monotonic() - start < 5
    assert r.result_conjunctD == set(sets[:5000]) | {frozenset({"Dx", "Dy"})}


# --- item 8: backward subsumption ---------------------------------------------------------------

def test_backward_subsumption_skips_incomparable_equal_size_clauses():
    # n clauses A <= P_i (pairwise incomparable) and A <= P_1 u C, which A <= P_1 subsumes
    h = graph()
    n = 30000
    for i in range(1, n + 1):
        add(h, {1}, {10 + i})
    add(h, {1}, {11, 5})
    start = time.monotonic()
    h.deleteRedundantEdges(time_budget=10.0)
    assert time.monotonic() - start < 10
    assert (frozenset({1}), frozenset({11, 5})) not in clauses(h)
    assert len(h.get_hyperedge_id_set()) == n


def test_backward_subsumption_policy():
    # deletes exactly the clauses subsumed by an eligible clause; keeps the first of equal ones
    h = graph('pre[r1]')
    add(h, {0}, {-1})                 # not eligible in pre[r]
    a = add(h, {1}, {2})
    add(h, {1, 3}, {2})
    add(h, {1}, {2, 4})
    b = add(h, {0}, {5})
    add(h, {6}, {5, 7})
    c = add(h, {1, 3}, {4})
    h.deleteRedundantEdges()
    assert clauses(h) == {(frozenset({0}), frozenset({-1})), (frozenset({1}), frozenset({2})),
                          (frozenset({0}), frozenset({5})), (frozenset({1, 3}), frozenset({4}))}
    assert {a, b, c} <= h.get_hyperedge_id_set()


# --- item 9: singleton conflicts propagated during concept elimination ------------------------

def test_singleton_conflicts_propagated_during_elimination(tmp_path):
    n = 14
    body = ["SubClassOf(:A ObjectSomeValuesFrom(:r ObjectUnionOf(" + " ".join(f":X{i}" for i in range(1, n + 1)) + ")))"]
    for i in range(1, n + 1):
        body += [f"SubClassOf(:X{i} ObjectSomeValuesFrom(:s :Y{i}))", f"SubClassOf(:X{i} ObjectSomeValuesFrom(:s :Z{i}))",
                 f"SubClassOf(:Y{i} owl:Nothing)", f"SubClassOf(:Z{i} owl:Nothing)"]
    result = run(tmp_path, "\n".join(body), ["A"])
    assert axioms(result.gm_star) == axioms(full("SubClassOf(:A owl:Nothing)"))
    assert result.seconds < 30


# --- item 11: useless nested conflicts ----------------------------------------------------------

def test_nested_conflicts_of_incompatible_parents_pruned(tmp_path):
    n = 14
    alls = " ".join(f"ObjectAllValuesFrom(:s :X{i}) ObjectAllValuesFrom(:s :Y{i})" for i in range(1, n + 1))
    body = ["SubClassOf(:A ObjectSomeValuesFrom(:r ObjectSomeValuesFrom(:s :W)))",
            f"SubClassOf(:B ObjectSomeValuesFrom(:r ObjectIntersectionOf({alls})))",
            "SubClassOf(ObjectIntersectionOf(" + " ".join(f":Z{i}" for i in range(1, n + 1)) + ") owl:Nothing)"]
    body += [f"SubClassOf(:X{i} :Z{i})\nSubClassOf(:Y{i} :Z{i})" for i in range(1, n + 1)]
    result = run(tmp_path, "\n".join(body), ["A", "B"])
    assert axioms(result.gm_star) == set()
    assert result.seconds < 30


def test_nested_conflicts_of_compatible_parents_kept(tmp_path):
    # B <= A r.(...): the r-successors can coincide, so A n B <= bot
    body = ["SubClassOf(:A ObjectSomeValuesFrom(:r ObjectSomeValuesFrom(:s :W)))",
            "SubClassOf(:B ObjectAllValuesFrom(:r ObjectIntersectionOf(ObjectAllValuesFrom(:s :X1) "
            "ObjectAllValuesFrom(:s :X2))))",
            "SubClassOf(ObjectIntersectionOf(:X1 :X2 :W) owl:Nothing)"]
    result = run(tmp_path, "\n".join(body), ["A", "B"])
    assert axioms(result.gm_star) == axioms(full("SubClassOf(ObjectIntersectionOf(:A :B) owl:Nothing)"))


def test_useless_definers_rule():
    h = graph('pre[r1]')
    # P, Q under E r1 (parents {}); DW under E s (parent P); DX under A s (parent Q)
    h.definer_literals = {'DP': {('E', 'r1')}, 'DQ': {('E', 'r1')}, 'DW': {('E', 's')},
                          'DX': {('A', 's')}, 'DU': {('A', 'r1')}, 'DV': {('A', 's')}}
    h.definer_parents = {'DW': frozenset({'DP'}), 'DX': frozenset({'DQ'}), 'DV': frozenset({'DU'})}
    h.iso_role = 'r1'
    assert h.unusable_definers({'DX'})            # needs E s.DW: parents {DP, DQ} unusable
    assert not h.unusable_definers({'DV'})        # parents {DU, DP}: E r1.DP with A r1.DU
    assert not h.unusable_definers({'DP'})        # exportable for r1
    assert h.unusable_definers({'DX', 'DV'})      # (b) with DW: {DQ, DU, DP} unusable


# --- item 12: shared definers and the ancestor flag ---------------------------------------------

def test_split_shared_definers_chain():
    # E t.D(k+1) shared under D(k) for two contexts (r and s): every level is split once
    H = Hypergraph_ont()
    n = 300
    cl = [[{1}, {frozenset(['E', 'r1', 'D1'])}], [{2}, {frozenset(['E', 'r2', 'D1'])}]]
    for k in range(1, n):
        cl.append([{f"D{k}"}, {frozenset(['E', 'r3', f"D{k + 1}"])}])
    cl.append([{f"D{n}"}, {3}])
    start = time.monotonic()
    out = H.split_shared_definers(cl)
    assert time.monotonic() - start < 10
    assert len(out) == 2 * (n + 1)
    groups = {}
    for t, h in out:
        parents = frozenset(x for x in t if isinstance(x, str))
        for x in h:
            if isinstance(x, frozenset):
                groups.setdefault(H.get_concept(x), set()).add((x, parents))
    assert all(len(g) == 1 for g in groups.values())


def test_shared_nested_restrictions(tmp_path):
    n = 300
    nest = ":X"
    for _ in range(n):
        nest = f"ObjectSomeValuesFrom(:t {nest})"
    body = f"SubClassOf(:A ObjectSomeValuesFrom(:r {nest}))\nSubClassOf(:B ObjectSomeValuesFrom(:s {nest}))\n" \
           "SubClassOf(:X owl:Nothing)"
    result = run(tmp_path, body, ["A", "B"])
    assert axioms(result.gm_star) == axioms(full("SubClassOf(:A owl:Nothing)\nSubClassOf(:B owl:Nothing)"))
