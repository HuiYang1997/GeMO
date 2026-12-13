"""GeMo gives the same gm*, gm, dm and statistics on every run of the same input, whatever
Python's string-hash seed (audit rounds 7 and 8: the iteration order of sets of names and edge
ids decided which of several equal derivations was recorded, and with it dm; a wall-clock
budget of the subsumption pass decided which clauses were kept). The determinism must come
from the algorithm itself: every computation below runs in a fresh interpreter with an explicit
PYTHONHASHSEED, and the results of the different seeds are compared byte for byte. The order
of the axioms in the input does not matter either."""
import hashlib
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SEEDS = ("1", "2", "3", "5")

P = "http://example.org/gemo-test#"
CASES = {
    # setA/case43: equally cheap proofs; dm had 2, 3 or 4 axioms depending on the seed
    "case43": ([
        "SubClassOf(<{p}C2> ObjectIntersectionOf(<{p}C1> ObjectSomeValuesFrom(<{p}r0> ObjectComplementOf(<{p}C1>))))",
        "SubClassOf(<{p}C0> ObjectAllValuesFrom(<{p}r0> ObjectSomeValuesFrom(<{p}r0> ObjectComplementOf(<{p}C2>))))",
        "SubClassOf(<{p}C0> ObjectAllValuesFrom(<{p}r0> ObjectIntersectionOf(ObjectUnionOf(<{p}C2> <{p}C1>) "
        "ObjectAllValuesFrom(<{p}r0> <{p}C1>))))",
        "EquivalentClasses(<{p}C0> ObjectAllValuesFrom(<{p}r0> ObjectAllValuesFrom(<{p}r0> <{p}C2>)))",
        "SubClassOf(<{p}C2> ObjectIntersectionOf(ObjectSomeValuesFrom(<{p}r0> ObjectSomeValuesFrom(<{p}r0> <{p}C0>)) "
        "ObjectSomeValuesFrom(<{p}r0> ObjectAllValuesFrom(<{p}r0> <{p}C0>))))",
        "SubClassOf(<{p}C0> <{p}C0>)",
    ], ["C0", "C2"], []),
    # equal resolvents A n B <= C from the first or the second axiom (concept elimination: the
    # premise pairs followed the iteration order of sets of edge ids)
    "resolvents": ([
        "SubClassOf(<{p}A> <{p}X>)",
        "SubClassOf(<{p}B> <{p}X>)",
        "SubClassOf(ObjectIntersectionOf(<{p}A> <{p}B> <{p}X>) <{p}C>)",
    ], ["A", "B", "C"], []),
    # D-Prop turns both restrictions into E r.top (it iterated a set of definer names)
    "dprop": ([
        "SubClassOf(<{p}A> ObjectSomeValuesFrom(<{p}r> <{p}B>))",
        "SubClassOf(<{p}A> ObjectSomeValuesFrom(<{p}r> <{p}C>))",
    ], ["A"], ["r"]),
    # role isolation and role elimination with several equally good conflicts
    "roles": ([
        "SubClassOf(<{p}A> ObjectSomeValuesFrom(<{p}s> <{p}X>))",
        "SubClassOf(<{p}A> ObjectSomeValuesFrom(<{p}s> <{p}Y>))",
        "SubClassOf(<{p}B> ObjectAllValuesFrom(<{p}s> ObjectComplementOf(<{p}X>)))",
        "SubClassOf(<{p}B> ObjectAllValuesFrom(<{p}s> ObjectComplementOf(<{p}Y>)))",
        "SubClassOf(<{p}C> ObjectAllValuesFrom(<{p}s> ObjectComplementOf(<{p}X>)))",
        "SubClassOf(<{p}A> ObjectSomeValuesFrom(<{p}r> ObjectIntersectionOf(<{p}X> <{p}Y>)))",
        "SubClassOf(<{p}X> ObjectSomeValuesFrom(<{p}r> <{p}Y>))",
    ], ["A", "B", "C"], ["r"]),
}

# runs in a fresh interpreter: computes every case (in both axiom orders) and prints digests
SCRIPT = r"""
import hashlib, json, sys
from gemo import compute_general_module
out = {}
for name, ont, sig in json.loads(sys.argv[1]):
    r = compute_general_module(ont, sig, deductive_module=True, general_module=True)
    assert r.status == "ok", (name, r.status, r.message)
    stats = {k: v for k, v in r.summary().items() if k not in ("time_seconds", "outputs")}
    out[name] = {"gm_star": r.gm_star, "gm": r.gm, "dm": r.deductive_module,
                 "stats": json.dumps(stats, sort_keys=True)}
print(json.dumps(out))
"""


def _write_cases(tmp_path):
    # (name, ontology, signature) per case, then the same with the axioms in reverse order
    jobs, reversed_jobs = [], []
    for name, (axioms, concepts, roles) in CASES.items():
        lines = [a.format(p=P) for a in axioms]
        sig = tmp_path / f"{name}.sig"
        sig.write_text(" ".join(P + c for c in concepts) + "\n" + " ".join(P + r for r in roles) + "\n")
        for order, body, target in (("", lines, jobs), ("-reversed", lines[::-1], reversed_jobs)):
            ont = tmp_path / f"{name}{order}.owl"
            ont.write_text("Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\nOntology(\n" + "\n".join(body) + "\n)\n")
            target.append((name + order, str(ont), str(sig)))
    return jobs, reversed_jobs


def _run(seed, jobs, tmp_path):
    env = dict(os.environ, PYTHONHASHSEED=seed)
    env["PYTHONPATH"] = ROOT + os.pathsep + env.get("PYTHONPATH", "")
    r = subprocess.run([sys.executable, "-c", SCRIPT, json.dumps(jobs)], cwd=tmp_path, env=env,
                       capture_output=True, timeout=600)
    assert r.returncode == 0, r.stderr.decode()
    return json.loads(r.stdout.decode().strip().splitlines()[-1])


def test_results_do_not_depend_on_the_hash_seed_or_the_axiom_order(tmp_path):
    jobs, reversed_jobs = _write_cases(tmp_path)
    # (the reversed inputs under the first seed only)
    results = {seed: _run(seed, jobs + (reversed_jobs if seed == SEEDS[0] else []), tmp_path) for seed in SEEDS}
    reference = results[SEEDS[0]]
    for seed in SEEDS[1:]:
        for name in results[seed]:
            for part in ("gm_star", "gm", "dm", "stats"):
                assert results[seed][name][part] == reference[name][part], (name, part, seed)
    for name in CASES:
        for part in ("gm_star", "gm", "dm", "stats"):
            assert reference[name + "-reversed"][part] == reference[name][part], (name, part)


def test_command_line_runs_are_reproducible(tmp_path):
    # the command line with explicit, different seeds (nothing re-executes the interpreter)
    jobs, _ = _write_cases(tmp_path)
    name, ont, sig = jobs[0]
    digests = set()
    for seed in ("1", "3"):
        out = tmp_path / f"run{seed}"
        out.mkdir()
        env = dict(os.environ, PYTHONHASHSEED=seed)
        env["PYTHONPATH"] = ROOT + os.pathsep + env.get("PYTHONPATH", "")
        r = subprocess.run([sys.executable, "-m", "gemo", ont, sig, "-o", str(out / "gm.owl"),
                            "--general-module", str(out / "g.owl"), "--deductive-module", str(out / "dm.owl")],
                           cwd=tmp_path, env=env, capture_output=True, timeout=300)
        assert r.returncode == 0, r.stderr.decode()
        digests.add(tuple(hashlib.sha256((out / f).read_bytes()).hexdigest() for f in ("gm.owl", "g.owl", "dm.owl")))
    assert len(digests) == 1
