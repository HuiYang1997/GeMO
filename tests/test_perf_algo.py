"""Small exponential witnesses for resolution and output factoring."""
from itertools import product

import pytest

from gemo.hypergraph_ont import ExprTable
from gemo.resolution import subH
from test_regressions_alg_r7 import A, E, I, N, NOT, S, U, axioms, full, run


@pytest.fixture
def compute(tmp_path, monkeypatch):
    # With 12 binary choices the old algorithms test at least 4096 partial
    # clauses. Stop early even on a slow machine. The largest count here is < 700.
    original = subH.find_subsumer
    calls = 0

    def counted(self, tail, head):
        nonlocal calls
        calls += 1
        assert calls <= 2000, "enumerating partial clauses"
        return original(self, tail, head)

    monkeypatch.setattr(subH, "find_subsumer", counted)

    def check(body, concepts, roles=()):
        result = run(tmp_path, body, concepts, roles, general_module=True)
        assert axioms(result.deductive_module) <= expected(body)
        return result

    return check


def expected(body):
    return axioms(full("\n".join(body)))


def test_jointly_redundant_pivots(compute):
    xs = [f":X{i}" for i in range(12)]
    bs, cs = ([f":{z}{i}" for i in range(3)] for z in "BC")
    cover = S(":A", U(I(*bs), I(*cs)))
    body = [S(":A", U(":G", ":H", *xs)), S(":G", I(*bs)), S(":H", I(*cs)), cover]
    body += [S(x, I(f":P{i}", f":Q{i}")) for i, x in enumerate(xs)]
    sig = ["A"] + [x[1:] for x in bs + cs] + [f"{z}{i}" for z in "PQ" for i in range(12)]
    r = compute(body, sig)
    assert axioms(r.gm_star) == axioms(r.gm) == expected([S(":A", U(b, c)) for b, c in product(bs, cs)])
    assert axioms(r.deductive_module) == expected([cover])


def test_equal_existential_fillers(compute):
    xs = [f":X{i}" for i in range(12)]
    body = [S(":A", E(role, x)) for x in xs for role in "rs"] + [S(I(*xs), N)]
    r = compute(body, ["A"], ["r", "s"])
    assert axioms(r.gm) == expected(body)
    assert axioms(r.gm_star) == expected([S(":A", E(role, "owl:Thing")) for role in "rs"])
    assert r.stats["dm"]["axioms"] == 2


@pytest.mark.parametrize("y", [":X", ":Y"])
def test_mixed_roles_need_both_partial_conclusions(compute, y):
    # Even with a shared filler, blocking r leaves an obligation on s and vice versa.
    body = [S(":A", U(E("r", ":X"), E("s", y))),
            S(":B", A("r", NOT(":X"))), S(":C", A("s", NOT(y)))]
    r = compute(body, ["A", "B", "C"], ["r", "s"])
    er, es = E("r", "owl:Thing"), E("s", "owl:Thing")
    assert axioms(r.gm_star) == expected([S(":A", U(er, es)), S(I(":A", ":B"), es),
                                          S(I(":A", ":C"), er), S(I(":A", ":B", ":C"), N)])
    assert axioms(r.deductive_module) == expected(body)


@pytest.mark.parametrize("nested", [True, False], ids=["isolation", "retained"])
def test_existential_disjunction(compute, nested):
    xs = [f":X{i}" for i in range(12)]
    bs = [f":B{i}" for i in range(12)]
    choice = U(*(E("s", x) for x in xs))
    body = [S(":A", E("r", choice) if nested else choice)]
    for b, x in zip(bs, xs):
        guard = A("s", NOT(x))
        body.append(S(b, A("r", guard) if nested else guard))
    r = compute(body, ["A"] + [b[1:] for b in bs], [] if nested else ["s"])
    conflict = S(I(":A", *bs), N)
    assert axioms(r.gm_star) == expected([conflict] if nested else [conflict, S(":A", E("s", "owl:Thing"))])
    merged = S(":A", E("s", U(*xs)))
    assert axioms(r.gm) == expected([conflict] if nested else [merged] + body[1:])
    assert axioms(r.deductive_module) == expected(body)


def test_incompatible_triples(compute):
    xs = [f":X{i}" for i in range(12)]
    groups = [[f":{z}{j}" for j in range(3)] for z in "UVW"]
    unions = [U(*g) for g in groups]
    blocker = S(I(*unions), N)
    body = [S(U(f":B{i}", f":C{i}"), A("r", x)) for i, x in enumerate(xs)]
    body += [S(u, A("r", y)) for u, y in zip(unions, (":Y", ":Z", ":K"))]
    body += [S(I(*xs, ":Y", ":Z", ":K"), N), blocker]
    sig = [f"{z}{i}" for z in "BC" for i in range(12)] + [x[1:] for g in groups for x in g]
    r = compute(body, sig, ["r"])
    assert axioms(r.gm_star) == expected([S(I(*triple), N) for triple in product(*groups)])
    assert axioms(r.deductive_module) == expected([blocker])


@pytest.mark.parametrize("dual", [False, True])
def test_factor_nested_shared_operand(dual):
    e = ExprTable()
    outer, inner, quant = (e.disj, e.conj, "some") if dual else (e.conj, e.disj, "all")
    p, q, s, t = (e.name(f"<urn:{name}>") for name in "PQSB")
    for level in range(20):
        left, right = inner([p, t]), inner([q, outer([s, t])])
        merged = outer([e.quant(quant, "r", left), e.quant(quant, "r", right)])
        if level:
            assert merged == e.quant(quant, "r", outer([inner([q, s]), inner([outer([p, q]), t])]))
        t = merged
    assert e.length[t] <= 5 * 20 + 1
