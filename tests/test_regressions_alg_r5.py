"""Regression tests for the fifth audit round (group alg: role isolation, concept and role
elimination, definer elimination, output, Horn encoding).

Run with:  python -m pytest tests   (needs Java on the PATH)
"""
import re
import time

from gemo import compute_general_module
from gemo import horn_encoding as he
from gemo.hypergraph_ont import ExprTable, canonical_axiom

P = "http://x.org/"
N = "owl:Nothing"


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


def n_axioms(text):
    return sum(1 for line in text.splitlines() if line.startswith("SubClassOf"))


def U(*xs):
    return "ObjectUnionOf(" + " ".join(xs) + ")"


def I(*xs):
    return "ObjectIntersectionOf(" + " ".join(xs) + ")"


def E(r, c):
    return f"ObjectSomeValuesFrom(:{r} {c})"


def A(r, c):
    return f"ObjectAllValuesFrom(:{r} {c})"


def S(a, b):
    return f"SubClassOf({a} {b})"


A_BOT = axioms(full("SubClassOf(:A owl:Nothing)"))


# --- deductive-module#8: exact integer proof costs ---------------------------------------------

def test_least_cost_justification_uses_exact_costs():
    # two proofs of X whose tree costs (about 2^62) differ by 1: with binary64 costs both were
    # equal and the inference recorded first (the more expensive one) won
    h = he.horn_encoding()
    for x in ("x", "y", "z1", "z2"):
        h.add_iniitial(x)
    a, b = "x", "y"
    for i in range(1, 62):
        h.add_inferences([a, b], f"a{i}")
        h.add_inferences([a, b], f"b{i}")
        a, b = f"a{i}", f"b{i}"
    h.clauses["X"] = [frozenset([a, "z1", "z2"]), frozenset([a, "z1"])]   # ordered on purpose
    assert h.search("X") == {"x", "y", "z1"}


# --- role-isolation#1: pairwise look-ahead in the role elimination -----------------------------

def test_role_elimination_pairwise_incompatible_positions(tmp_path):
    n = 24
    body = [S(U(f":B{i}", f":C{i}"), A("r", f":X{i}")) for i in range(n)]
    body += [S(U(":U1", ":U2", ":U3"), E("r", ":Y")), S(U(":V1", ":V2", ":V3"), A("r", ":Z")),
             S(I(*[f":X{i}" for i in range(n)], ":Y", ":Z"), N),
             S(I(U(":U1", ":U2", ":U3"), U(":V1", ":V2", ":V3")), N)]
    sig = [f"{x}{i}" for x in "BC" for i in range(n)] + [f"{x}{j}" for x in "UV" for j in (1, 2, 3)]
    result = run(tmp_path, "\n".join(body), sig)
    expected = {canonical_axiom(full(S(I(f":U{j}", f":V{k}"), N))) for j in (1, 2, 3) for k in (1, 2, 3)}
    assert axioms(result.gm_star) == expected
    assert result.seconds < 30


# --- role-isolation#3: jointly contradictory unconditional universals --------------------------

def test_jointly_contradictory_unconditional_universals(tmp_path):
    n = 20
    body = [S(":A", E("r", U(*[f":X{i}" for i in range(n)])))]
    for i in range(n):
        body += [S(f":X{i}", E("s", f":Y{i}")), S(f":X{i}", E("s", f":Z{i}"))]
    body += [S("owl:Thing", A("s", ":P")), S("owl:Thing", A("s", ":Q")), S("owl:Thing", A("s", ":R")),
             S(I(":P", ":Q", ":R"), N)]
    result = run(tmp_path, "\n".join(body), ["A"])
    assert axioms(result.gm_star) == A_BOT
    assert result.seconds < 30


# --- role-isolation#4: useless definer sets one ancestor level up -----------------------------

def test_useless_definers_recursive(tmp_path):
    n = 20
    inner = I(*[A("t", f":{x}{i}") for i in range(n) for x in "XY"])
    body = [S(":A", E("r", E("s", E("t", ":W")))), S(":B", E("r", A("s", inner)))]
    for i in range(n):
        body += [S(f":X{i}", f":Z{i}"), S(f":Y{i}", f":Z{i}")]
    body += [S(I(":W", *[f":Z{i}" for i in range(n)]), N)]
    result = run(tmp_path, "\n".join(body), ["A", "B"])
    assert axioms(result.gm_star) == set()
    assert result.seconds < 30


# --- role-isolation#5: subsumption on the star module ------------------------------------------

def test_star_module_subsumption_before_role_isolation(tmp_path):
    n = 20
    body = [S(":A", N), S(":A", E("r", ":W"))]
    for i in range(n):
        body += [S(":B", A("r", f":X{i}")), S(":B", A("r", f":Y{i}")), S(f":X{i}", f":Z{i}"),
                 S(f":Y{i}", f":Z{i}")]
    body += [S(I(*[f":Z{i}" for i in range(n)]), N)]
    result = run(tmp_path, "\n".join(body), ["A", "B"])
    assert axioms(result.gm_star) == A_BOT
    assert n_axioms(result.deductive_module) == 1
    assert result.seconds < 30


# --- definer-elim-output#1: unreachable cycles during concept elimination ----------------------

def test_unreachable_cycle_through_forgotten_name(tmp_path):
    n = 20
    inner = I(*[A("s", f":{x}{i}") for i in range(n) for x in "XY"])
    body = [S(":A", ":G"), S(":G", N), S(":A", E("r", ":L")), S(":L", E("r", ":L")), S(":L", E("r", inner))]
    for i in range(n):
        body += [S(f":X{i}", f":Z{i}"), S(f":Y{i}", f":Z{i}")]
    body += [S(I(*[f":Z{i}" for i in range(n)]), N)]
    result = run(tmp_path, "\n".join(body), ["A"], ["r", "s"], general_module=True)
    assert axioms(result.gm_star) == A_BOT
    assert axioms(result.gm) == A_BOT
    assert n_axioms(result.deductive_module) == 2
    assert result.seconds < 30


# --- definer-elim-output#2 / deductive-module#3: bounded restriction merging -------------------

def test_distinct_merges_bounded(tmp_path):
    n = 24
    body = [S(":A", E("t", ":P")), S(":A", U(E("t", ":V"), E("s", ":X0"))), S(":V", ":P")]
    for i in range(n):
        body += [S(f":X{i}", A("r", f":X{i + 1}")), S(f":X{i}", A("s", f":X{i + 1}")), S(f":X{i}", A("r", ":Y0"))]
    body += [S(f":X{n}", ":Q")]
    for j in range(n):
        body += [S(f":Y{j}", f":B{j}")]
        if j + 1 < n:
            body += [S(f":Y{j}", A("r", f":Y{j + 1}")), S(f":Y{j}", A("s", f":Y{j + 1}"))]
    result = run(tmp_path, "\n".join(body), ["A", "P", "Q"] + [f"B{j}" for j in range(n)], ["r", "s", "t"])
    assert axioms(result.gm_star) == axioms(full(S(":A", E("t", ":P"))))
    assert result.seconds < 30


def test_merge_budget_keeps_equivalent_expressions():
    E_ = ExprTable()
    E_.MERGE_BUDGET = E_.MERGE_FACTOR = 0
    p, q = E_.name("<p>"), E_.name("<q>")
    c = E_.conj([E_.quant('all', 'r', p), E_.quant('all', 'r', q)])
    assert E_.nodes[c][0] == 'and'    # kept apart (equivalent to A r.(p n q))


# --- definer-elim-output#3 / deductive-module#4: subsumption hidden by merging -----------------

def test_output_subsumption_with_split_restrictions(tmp_path):
    n = 10
    body = [S(":A", E("r", U(":P", ":Q"))), S(":A", U(E("r", ":P"), ":H")), S(":H", E("r", U(":Q", ":Z0")))]
    for i in range(n):
        body += [S(f":Z{i}", E("s", f":Z{i + 1}")), S(f":Z{i}", E("t", f":Z{i + 1}"))]
    body += [S(f":Z{n}", ":B")]
    result = run(tmp_path, "\n".join(body), ["A", "P", "Q", "B"], ["r", "s", "t"])
    assert axioms(result.gm_star) == axioms(full(S(":A", E("r", U(":P", ":Q")))))
    assert n_axioms(result.deductive_module) == 1
    assert result.stats["gm_star"]["length"] == 4


# --- definer-elim-output#7: E r.top u A r.bot ----------------------------------------------------

def test_dual_restriction_tautology(tmp_path):
    result = run(tmp_path, "\n".join([S(":A", U(E("r", ":X"), A("r", ":Y"))), S(":Y", N)]), ["A"], ["r"])
    assert axioms(result.gm_star) == set()
    assert n_axioms(result.deductive_module) == 0


def test_dual_restriction_tautology_unit():
    E_ = ExprTable()
    p, a = E_.name("<p>"), E_.name("<a>")
    some_top, all_bot = E_.quant('some', 'r', E_.TOP), E_.quant('all', 'r', E_.BOT)
    assert E_.is_tautology(a, E_.disj([some_top, all_bot]))
    assert E_.is_tautology(E_.conj([some_top, all_bot]), p)
    assert E_.is_tautology(a, E_.disj([E_.quant('some', 'r', p), E_.quant('all', 'r', E_.neg(p))]))
    assert not E_.is_tautology(a, E_.disj([E_.quant('some', 'r', p), E_.quant('all', 'r', p)]))
    assert not E_.is_tautology(a, E_.disj([E_.quant('some', 's', E_.TOP), all_bot]))


# --- definer-elim-output#9 / deductive-module#9: factor without quadratic absorption ------------

def test_factor_many_singletons_fast():
    E_ = ExprTable()
    names = [E_.name(f"<p{i}>") for i in range(30000)]
    start = time.monotonic()
    c = E_.factor([[x] for x in names] + [[names[0], names[1]]])
    assert time.monotonic() - start < 5
    assert E_.nodes[c] == ('and', frozenset(names))


# --- definer-elim-output#10: D-Prop visits the literals of the definer only --------------------

def test_d_prop_many_roles(tmp_path):
    n = 40
    body = [S(":A", E(f"r{i}", ":B")) for i in range(n)] + [S(":A", A("r0", ":C")), S(":C", ":B")]
    result = run(tmp_path, "\n".join(body), ["A", "B"], [f"r{i}" for i in range(n)])
    expected = {canonical_axiom(full(S(":A", E(f"r{i}", ":B")))) for i in range(n)}
    expected.add(canonical_axiom(full(S(":A", A("r0", ":B")))))
    assert axioms(result.gm_star) == expected


# --- definer-elim-output#11: factored defining clauses are tautologies -------------------------

def test_factored_defining_clauses_not_written(tmp_path):
    result = run(tmp_path, S(":A", E("r", U(I(":P", ":Q"), ":R"))), ["A", "P", "Q", "R"], ["r"],
                 general_module=True)
    expected = axioms(full(S(":A", E("r", U(I(":P", ":Q"), ":R")))))
    assert axioms(result.gm) == expected
    assert axioms(result.gm_star) == expected
    assert result.stats["gm"]["clauses"] == 1


def test_recursive_tautology_unit():
    E_ = ExprTable()
    p, q, r = (E_.name(f"<{x}>") for x in "pqr")
    assert E_.is_tautology(E_.disj([E_.conj([p, q]), r]), E_.disj([p, r]))
    assert not E_.is_tautology(E_.disj([E_.conj([p, q]), r]), p)
    assert E_.is_tautology(p, E_.disj([E_.conj([E_.disj([p, q]), E_.disj([p, r])]), q]))


# --- deductive-module#5: one Horn atom for the common premises of a conD-Elim scheme ------------

def test_cond_elim_shares_common_premises(tmp_path, monkeypatch):
    m, n = 200, 30
    count = [0]
    orig = he.horn_encoding.add_inferences

    def add(self, pre, con):
        pre = list(pre)
        count[0] += len(pre)
        return orig(self, pre, con)

    monkeypatch.setattr(he.horn_encoding, "add_inferences", add)
    body = [S(f":A{i}", E("r", ":Z")) for i in range(m)]
    body += [S("owl:Thing", A("r", f":X{j}")) for j in range(n)]
    body += [S(I(":Z", *[f":X{j}" for j in range(n)]), N)]
    result = run(tmp_path, "\n".join(body), [f"A{i}" for i in range(m)], ["r"])
    assert axioms(result.gm_star) == {canonical_axiom(full(S(f":A{i}", N))) for i in range(m)}
    assert n_axioms(result.deductive_module) == m + n + 1
    assert count[0] < 20 * m      # was about m * (n + 2) for the conD-Elim conclusions alone
