"""Regression tests for the seventh audit round (group alg: output comparison, role elimination,
merge budget and reproducibility, Horn encoding).

Run with:  python -m pytest tests   (needs Java on the PATH)
"""
import os
import random
import re
import subprocess
import sys
import time

from gemo import compute_general_module
from gemo import horn_encoding as he
from gemo.hypergraph_ont import ExprTable, canonical_axiom

P = "http://x.org/"
N = "owl:Nothing"
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def axioms(text):
    return {canonical_axiom(line.strip()) for line in text.splitlines()
            if re.match(r"\s*(SubClassOf|EquivalentClasses|DisjointClasses)\(", line)}


def full(text):
    return re.sub(r"(?<!\w):(\w+)", lambda m: f"<{P}{m.group(1)}>", text)


def write(tmp_path, body, concepts, roles=(), name="o"):
    ont, sig = tmp_path / f"{name}.owl", tmp_path / f"{name}.sig"
    ont.write_text(f"Prefix(:=<{P}>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n"
                   f"Ontology(<{P}o>\n" + "\n".join(body) + "\n)\n")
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


def z_chain(n):
    # Z_0 <= E t.Z_1 u E u.Z_1, ...: D-Prop gives Z_0 a filler with 2^n paths (> PATH_LIMIT)
    body = [S(f":Z{i}", U(E("t", f":Z{i + 1}"), E("u", f":Z{i + 1}"))) for i in range(n)]
    return body + [S(f":Z{n}", ":B")]


# --- alg#1 / io#7: paths split to different depths are compared one level too ------------------

def test_output_subsumption_mixed_split_depths(tmp_path):
    # E r.E s.P (path (rs, P)) entails E r.(E s.P u Z_0) (too many paths: split one level,
    # (r, E s.P)); the comparison of one level (audit round 5) shows it
    body = [S(":A", E("r", E("s", ":P"))), S(":A", E("r", U(E("s", ":P"), ":Z0")))] + z_chain(10)
    result = run(tmp_path, body, ["A", "P", "B"], ["r", "s", "t", "u"])
    assert axioms(result.gm_star) == axioms(full(S(":A", E("r", E("s", ":P")))))
    assert n_axioms(result.deductive_module) == 1      # were 2 axioms (length 3078) and 13


# --- alg#2 / io#7: tautologies through restrictions split to different depths -------------------

def _big(E_, n):
    x = E_.name("<b>")
    for _ in range(n):
        x = E_.disj([E_.quant('some', 't', x), E_.quant('some', 'u', x)])
    return x


def test_tautology_restriction_paths_unit():
    E_ = ExprTable()
    a, p = E_.name("<a>"), E_.name("<p>")
    big = _big(E_, 12)      # 2^12 paths
    some = E_.quant('some', 'r', E_.disj([E_.quant('some', 's', p), big]))
    univ = E_.quant('all', 'r', E_.quant('all', 's', E_.neg(p)))
    assert E_.is_tautology(a, E_.disj([some, univ]))
    univ_t = E_.quant('all', 'r', E_.quant('all', 't', E_.neg(p)))
    assert not E_.is_tautology(a, E_.disj([some, univ_t]))
    # dually: A r.(A s.P n big') n E r.E s.(not P) <= bot
    big_all = E_.quant('all', 'r', E_.conj([E_.quant('all', 's', p), E_.quant('all', 't', big)]))
    assert E_.is_tautology(E_.conj([big_all, E_.quant('some', 'r', E_.quant('some', 's', E_.neg(p)))]), E_.BOT)
    assert not E_.is_tautology(E_.conj([big_all, E_.quant('some', 'r', E_.quant('some', 's', p))]), E_.BOT)


def test_tautology_mixed_split_depths(tmp_path):
    body = [S(":A", U(E("r", U(E("s", ":P"), ":Z0")), A("r", A("s", NOT(":P")))))] + z_chain(10)
    result = run(tmp_path, body, ["A", "P", "B"], ["r", "s", "t", "u"])
    assert axioms(result.gm_star) == set()          # was one axiom of length 3077
    assert n_axioms(result.deductive_module) == 0   # was 12


# --- alg#3 / io#8: the first-pair test of doomed also after the fixpoint budget -----------------

def test_doomed_pair_test_after_fixpoint_budget(tmp_path):
    # H is mandatory, H n U0 <= bot removes U0 and exposes G (a second pass); the 125 + 3
    # alternatives left used up the budget of the passes, which skipped the pair test of the
    # incompatible U, V positions: 2^m intermediate clauses (m = 10: > 120 s, now ~4 s)
    m = 10
    us, vs = [f":U{j}" for j in range(1, 126)], [":V1", ":V2", ":V3"]
    body = [S(U(f":B{i}", f":C{i}"), A("r", f":X{i}")) for i in range(m)]
    body += [S(U(":U0", I(":G", U(*us))), E("r", ":Y")), S(I(":H", U(*vs)), A("r", ":Z")),
             S(I(*[f":X{i}" for i in range(m)], ":Y", ":Z"), N), S(I(":H", ":U0"), N)]
    body += [S(I(u, v), N) for u in us for v in vs]
    sig = ["G", "H", "U0"] + [f"{x}{i}" for x in "BC" for i in range(m)] + [x[1:] for x in us + vs]
    result = run(tmp_path, body, sig)
    expected = {canonical_axiom(full(S(I(u, v), N))) for u in us for v in vs}
    assert axioms(result.gm_star) == expected | axioms(full(S(I(":H", ":U0"), N)))
    assert result.seconds < 60


# --- alg#4: a budget per role group, results independent of the order of requests --------------

def _chain(E_, leaf, d):
    x = E_.name(leaf)
    for _ in range(d):
        x = E_.disj([E_.quant('some', 'r', x), E_.quant('some', 's', x)])
    return x


def _request(E_, extra):
    k, p, q = E_.name("<k>"), E_.name("<p>"), E_.name("<q>")
    ops = [E_.quant('some', 'a', _chain(E_, "<x>", 4)), E_.quant('some', 'a', _chain(E_, "<y>", 4)),
           E_.quant('some', 'z', E_.conj([k, p])), E_.quant('some', 'z', E_.conj([k, q]))]
    return E_.disj(ops + [E_.name(n) for n in extra])


def _table(budget):
    E_ = ExprTable()
    E_.MERGE_BUDGET, E_.MERGE_FACTOR = budget, 0
    return E_


def test_merge_budget_per_role_group():
    # the costly 'a' group used up the budget before the cheap 'z' group
    E_ = _table(4)
    res = E_.text(_request(E_, []))
    assert "(some <z> (and (or <p> <q>) <k>))" in res


def test_request_result_independent_of_earlier_requests():
    # an incomplete (or complete) merge memoised by an earlier request was reused without
    # spending the budget: the result of a request depended on the requests made before it
    E1 = _table(4)
    r1 = E1.text(_request(E1, ["<w>"]))
    E2 = _table(4)
    _request(E2, [])
    assert E2.text(_request(E2, ["<w>"])) == r1

    def chain2(E_, leaf):
        xs = [E_.name(leaf)]
        for _ in range(5):
            xs.append(E_.disj([E_.quant('some', 'r', xs[-1]),
                               E_.quant('some', 's', E_.conj([xs[-1], E_.name(leaf + "'")]))]))
        return xs

    for budget in range(1, 16):
        res = []
        for prior in (False, True):
            E_ = _table(budget)
            xs, ys = chain2(E_, "<x>"), chain2(E_, "<y>")
            if prior:
                for i in range(5):
                    E_.disj([xs[i], ys[i]])
            res.append(E_.text(E_.disj([E_.quant('some', 'a', xs[5]), E_.quant('some', 'a', ys[5])])))
        assert res[0] == res[1], budget


def test_request_results_independent_of_creation_order():
    # the same expressions built in different orders (different node ids) and with a small budget
    def build(E_, spec, memo):
        if spec not in memo:
            k = spec[0]
            if k == 'n':
                memo[spec] = E_.name(f"<{spec[1]}>")
            elif k in ('some', 'all'):
                memo[spec] = E_.quant(k, spec[1], build(E_, spec[2], memo))
            else:
                ops = [build(E_, x, memo) for x in spec[1]]
                memo[spec] = E_.conj(ops) if k == 'and' else E_.disj(ops)
        return memo[spec]

    def spec(rng, d):
        if d == 0 or rng.random() < 0.2:
            return ('n', rng.choice("pqrs"))
        k = rng.choice(['some', 'all', 'and', 'or'])
        if k in ('some', 'all'):
            return (k, rng.choice("aab"), spec(rng, d - 1))
        return (k, tuple(spec(rng, d - 1) for _ in range(rng.randint(2, 4))))

    for seed in range(40):
        rng = random.Random(seed)
        specs = [spec(rng, 6) for _ in range(6)]
        outs = []
        for order in (specs, specs[::-1], specs[3:] + specs[:3]):
            E_ = _table(2)
            memo = {}
            for s in order:
                build(E_, s, memo)
            outs.append([E_.text(memo[s]) for s in specs])
        assert outs[0] == outs[1] == outs[2], seed


def _a4_body(n):
    # audit round 7, alg#4: merging the 'a' restrictions needs > 1000 distinct merges
    F = I(":K", U(":P", ":Q"))
    L = [E("a", f":X{i}") for i in range(n + 1)]
    kp, kq = E("z", I(":K", ":P")), E("z", I(":K", ":Q"))
    body = [S(":A", E("z", F)), S(":A", U(*L, kp, kq)), S(":B", E("z", F)), S(":B", U(":R", *L, kp, kq)),
            S(":X0", E("r", ":U0"))]
    body += [S(f":X{i}", U(E("r", f":X{i - 1}"), E("s", f":X{i - 1}"))) for i in range(1, n + 1)]
    body += [S(f":U{i}", U(f":T{i}", E("r", f":U{i + 1}"), E("s", f":U{i + 1}"))) for i in range(n - 1)]
    body += [S(f":U{n - 1}", f":T{n - 1}")]
    return body, ["A", "B", "K", "P", "Q", "R"] + [f"T{i}" for i in range(n)], ["a", "r", "s", "z"]


def test_merge_budget_independent_groups_pipeline(tmp_path):
    body, concepts, roles = _a4_body(10)
    result = run(tmp_path, body, concepts, roles)
    F = I(":K", U(":P", ":Q"))
    assert axioms(result.gm_star) == axioms(full(S(":A", E("z", F)) + "\n" + S(":B", E("z", F))))
    assert n_axioms(result.deductive_module) == 2   # gm* was 132 MB (one axiom with 2^19 paths)


def test_runs_reproducible(tmp_path):
    # the same input, with its axioms in different orders and different hash seeds (set
    # iteration order), gives byte-identical outputs
    body, concepts, roles = _a4_body(8)
    outputs = []
    for k, seed in enumerate(("1", "2", "3")):
        order = list(body)
        random.Random(k).shuffle(order)
        ont, sig = write(tmp_path, order if k else body, concepts, roles, name=f"o{k}")
        out = [tmp_path / f"{x}{k}.owl" for x in ("gmstar", "gm", "dm")]
        env = dict(os.environ, PYTHONHASHSEED=seed)
        subprocess.run([sys.executable, "-m", "gemo", str(ont), str(sig), "-o", str(out[0]),
                        "--general-module", str(out[1]), "--deductive-module", str(out[2]),
                        "--timeout", "120"], cwd=ROOT, env=env, check=True, capture_output=True)
        outputs.append([sorted(p.read_text().splitlines()) for p in out])
    assert outputs[0] == outputs[1] == outputs[2]


# --- alg#7: one Horn atom for the premises shared by the conclusions of pattern (a) -------------

def test_singleton_conflict_shared_premises_atom(tmp_path, monkeypatch):
    m = n = 150
    refs = [0]
    orig = he.horn_encoding.add_inferences

    def add(self, pre, con):
        refs[0] += len(pre)
        return orig(self, pre, con)

    monkeypatch.setattr(he.horn_encoding, "add_inferences", add)
    body = [S(f":A{i}", E("r", f":B{i}")) for i in range(m)]
    body += [S(U(*[f":B{i}" for i in range(m)]), E("s", ":Y"))]
    body += [S("owl:Thing", A("s", f":X{j}")) for j in range(n)]
    body += [S(I(":Y", *[f":X{j}" for j in range(n)]), N)]
    result = run(tmp_path, body, [f"A{i}" for i in range(m)])
    assert axioms(result.gm_star) == {canonical_axiom(full(S(f":A{i}", N))) for i in range(m)}
    assert refs[0] < 20 * (m + n)       # was about m * n
