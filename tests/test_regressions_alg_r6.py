"""Regression tests for the sixth audit round (group alg: role isolation, concept and role
elimination, output, Horn encoding).

Run with:  python -m pytest tests   (needs Java on the PATH)
"""
import re
import sys
import time

from gemo import compute_general_module
from gemo import resolution as rs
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


def NOT(c):
    return f"ObjectComplementOf({c})"


def S(a, b):
    return f"SubClassOf({a} {b})"


A_BOT = axioms(full("SubClassOf(:A owl:Nothing)"))


# --- alg#7 / io#8: the merge budget is per request ----------------------------------------------

def test_merge_budget_per_request():
    # a request that uses up its budget does not disable the merges of later requests
    E_ = ExprTable()
    E_.MERGE_BUDGET, E_.MERGE_FACTOR = 3, 0
    E_.merge_budget = 3     # (a table-wide budget before audit round 6)
    names = [E_.name(f"<n{i}>") for i in range(20)]
    E_.disj([E_.quant('some', f"w{i}", x) for i in range(10) for x in names[:2]])   # 10 merges
    p, q, f = E_.name("<p>"), E_.name("<q>"), E_.name("<f>")
    c = E_.conj([E_.quant('all', 'u', E_.disj([p, f])), E_.quant('all', 'u', E_.disj([q, f]))])
    assert E_.nodes[c][0] == 'all'    # A u.((p n q) u f)
    assert E_.length[c] == 4


def test_merge_budget_does_not_duplicate_chain(tmp_path):
    # round-5 def#2 family (many distinct merges) below a chain that needs a merge per level
    n = 16
    body = [S(":A", E("u", ":T0"))]
    for i in range(n):
        body += [S(f":T{i}", A("u", I(":P", f":T{i + 1}"))), S(f":T{i}", A("u", I(":Q", f":T{i + 1}")))]
    body += [S(f":T{n}", E("t", ":P")), S(f":T{n}", U(E("t", ":V"), E("s", ":X0"))), S(":V", ":P")]
    for i in range(n):
        body += [S(f":X{i}", A("r", f":X{i + 1}")), S(f":X{i}", A("s", f":X{i + 1}")), S(f":X{i}", A("r", ":Y0"))]
    body += [S(f":X{n}", ":Q")]
    for j in range(n):
        body += [S(f":Y{j}", f":B{j}")]
        if j < n - 1:
            body += [S(f":Y{j}", A("r", f":Y{j + 1}")), S(f":Y{j}", A("s", f":Y{j + 1}"))]
    result = run(tmp_path, "\n".join(body), ["A", "P", "Q"] + [f"B{j}" for j in range(n)], ["u", "t", "r", "s"])
    assert n_axioms(result.gm_star) == 1
    assert result.stats["gm_star"]["length"] < 10 * n     # was 393214 (2^n copies)


# --- alg#8 / io#9: tautologies through merged existential restrictions -------------------------

def test_tautology_through_merged_existentials_unit():
    E_ = ExprTable()
    a, p, q = E_.name("<a>"), E_.name("<p>"), E_.name("<q>")
    merged = E_.disj([E_.quant('some', 'r', p), E_.quant('some', 'r', q)])
    assert E_.nodes[merged][0] == 'some'    # E r.(p u q)
    assert E_.is_tautology(a, E_.disj([merged, E_.quant('all', 'r', E_.neg(p))]))
    assert not E_.is_tautology(a, E_.disj([merged, E_.quant('all', 'r', E_.neg(a))]))
    # dually A r.(p n q) n E r.(not p) <= bot
    univ = E_.conj([E_.quant('all', 'r', p), E_.quant('all', 'r', q)])
    assert E_.is_tautology(E_.conj([univ, E_.quant('some', 'r', E_.neg(p))]), E_.BOT)
    # nested: E r.E s.(p u q) u A r.A s.(not p)
    nested = E_.quant('some', 'r', E_.quant('some', 's', E_.disj([p, q])))
    assert E_.is_tautology(a, E_.disj([nested, E_.quant('all', 'r', E_.quant('all', 's', E_.neg(p)))]))
    assert not E_.is_tautology(a, E_.disj([nested, E_.quant('all', 'r', E_.quant('all', 't', E_.neg(p)))]))


def test_tautology_through_merged_existentials(tmp_path):
    n = 10
    body = [S(":A", U(E("r", ":U"), A("r", ":V"), E("r", ":Q"), E("s", ":Z0"))), S(":U", ":P"), S(":V", NOT(":P"))]
    for i in range(n):
        body += [S(f":Z{i}", E("t", f":Z{i + 1}")), S(f":Z{i}", E("u", f":Z{i + 1}"))]
    body += [S(f":Z{n}", ":B")]
    result = run(tmp_path, "\n".join(body), ["A", "P", "Q", "B"], ["r", "s", "t", "u"])
    assert axioms(result.gm_star) == set()        # was one axiom of length 3077
    assert n_axioms(result.deductive_module) == 0


# --- alg#10: output subsumption through nested existential restrictions -------------------------

def test_output_subsumption_nested_restrictions(tmp_path):
    n = 10
    body = [S(":A", E("r", E("s", U(":P", ":Q")))), S(":A", E("r", E("s", U(":P", ":Q", ":Z0"))))]
    for i in range(n):
        body += [S(f":Z{i}", E("t", f":Z{i + 1}")), S(f":Z{i}", E("u", f":Z{i + 1}"))]
    body += [S(f":Z{n}", ":B")]
    result = run(tmp_path, "\n".join(body), ["A", "P", "Q", "B"], ["r", "s", "t", "u"])
    assert axioms(result.gm_star) == axioms(full(S(":A", E("r", E("s", U(":P", ":Q"))))))
    assert n_axioms(result.deductive_module) == 1


def test_paths_bounded_on_shared_dag():
    # E r.(E s.X_1 u E t.X_1), X_i = E r.(E s.X_(i+1) u E t.X_(i+1)): 2^n paths, split one level
    E_ = ExprTable()
    x = E_.name("<b>")
    for i in range(40):
        x = E_.quant('some', 'r', E_.disj([E_.quant('some', 's', x), E_.quant('some', 't', x)]))
    start = time.monotonic()
    paths = E_.side_paths(x, 'some')
    assert time.monotonic() - start < 2
    assert len(paths) == 2


# --- alg#4: complete pairwise test of the two largest positions ---------------------------------

def test_role_elimination_pairwise_large_positions(tmp_path):
    n, nu, nv = 20, 12, 11
    us, vs = [f":U{j}" for j in range(nu)], [f":V{k}" for k in range(nv)]
    body = [S(U(f":B{i}", f":C{i}"), A("r", f":X{i}")) for i in range(n)]
    body += [S(U(*us), E("r", ":Y")), S(U(*vs), A("r", ":Z")), S(I(*[f":X{i}" for i in range(n)], ":Y", ":Z"), N)]
    body += [S(I(u, v), N) for u in us for v in vs]
    sig = [f"{x}{i}" for x in "BC" for i in range(n)] + [x[1:] for x in us + vs]
    result = run(tmp_path, "\n".join(body), sig)
    assert axioms(result.gm_star) == {canonical_axiom(full(S(I(u, v), N))) for u in us for v in vs}
    assert result.seconds < 30


# --- alg#5: no depth bound in the uselessness test ---------------------------------------------

def _chain(q, depth, c):
    for k in range(depth, 0, -1):
        c = q(f"s{k}", c)
    return c


def test_useless_definers_deep_chain(tmp_path):
    n, depth = 20, 300
    inner = I(*[A("t", f":{x}{i}") for i in range(n) for x in "XY"])
    body = [S(":A", E("r", _chain(E, depth, E("t", ":W")))), S(":B", E("r", _chain(A, depth, inner)))]
    for i in range(n):
        body += [S(f":X{i}", f":Z{i}"), S(f":Y{i}", f":Z{i}")]
    body += [S(I(":W", *[f":Z{i}" for i in range(n)]), N)]
    result = run(tmp_path, "\n".join(body), ["A", "B"])
    assert axioms(result.gm_star) == set()
    assert result.seconds < 30


# --- alg#6: role-isolation metadata from the subsumption-minimal star module --------------------

def test_star_module_subsumed_existential_orphan_definer(tmp_path):
    n = 20
    body = [S(":A", N), S(":A", E("r", ":W")), S(":S", E("r", ":A"))]
    for i in range(n):
        body += [S(":B", A("r", f":X{i}")), S(":B", A("r", f":Y{i}")), S(f":X{i}", f":Z{i}"),
                 S(f":Y{i}", f":Z{i}")]
    body += [S(I(":W", *[f":Z{i}" for i in range(n)]), N)]
    result = run(tmp_path, "\n".join(body), ["A", "B", "S"])
    assert axioms(result.gm_star) == A_BOT | axioms(full(S(":S", N)))
    assert result.seconds < 30


# --- alg#9: a conflict with one existential and unconditional universals -----------------------

def test_conflict_one_existential_unconditional_universals(tmp_path):
    n = 20
    body = [S(":A", E("r", U(*[f":X{i}" for i in range(n)])))]
    for i in range(n):
        body += [S(f":X{i}", E("s", f":Y{i}")), S(f":X{i}", E("s", f":Z{i}")),
                 S("owl:Thing", A("s", NOT(f":Y{i}"))), S("owl:Thing", A("s", NOT(f":Z{i}")))]
    result = run(tmp_path, "\n".join(body), ["A"])
    assert axioms(result.gm_star) == A_BOT
    assert result.seconds < 30


# --- alg#11: the common premises of a scheme are not copied into every partial conclusion -------

def test_scheme_partial_conclusions_store_suffixes_only(tmp_path, monkeypatch):
    # white box: the partial conclusions of apply_role_rule (inspected when the conclusions are
    # added) store only the premises of the positions with several alternatives
    m, n = 200, 100
    stored = [0]
    orig = rs.subH.add_derived_clause

    def add(self, tail, head, pre_edges):
        partial = sys._getframe(1).f_locals.get("partial")
        if partial:
            stored[0] = max(stored[0], sum(len(v) for v in partial.values()))
        return orig(self, tail, head, pre_edges)

    monkeypatch.setattr(rs.subH, "add_derived_clause", add)
    body = [S(U(*[f":A{i}" for i in range(m)]), E("r", ":Z"))]
    body += [S("owl:Thing", A("r", f":X{j}")) for j in range(n)]
    body += [S(I(":Z", *[f":X{j}" for j in range(n)]), N)]
    result = run(tmp_path, "\n".join(body), [f"A{i}" for i in range(m)], ["r"])
    assert axioms(result.gm_star) == {canonical_axiom(full(S(f":A{i}", N))) for i in range(m)}
    assert 0 < stored[0] <= 2 * m      # was m * (n + 1)
