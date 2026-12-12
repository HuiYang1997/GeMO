"""Semantic regression suite for GeMo.

    python tests/run_suite.py CASE_DIR [--jobs 8] [--timeout 120] [--dm] [--out RESULTS.jsonl]
    python tests/run_suite.py --generate N --seed S [--short-names] ...

For every CASE.owl / CASE.sig pair, runs `python -m gemo` and checks the results with the
HermiT/LETHE oracle tests/oracle/GeMoOracle.java (compiled on first use):
  * gm*  : O |= gm* (sound) and gm* |= every sampled Sigma-entailment of O and LETHE's UI;
  * dm   : dm subset of O, and the same entailment checks.
A case fails if GeMo crashes/times out or the oracle reports unsound / lost entailments.
GeMo is always run from this checkout (whatever the caller's working directory); the
directory of the gemo package that was run is printed and stored in every --out record.
(The LETHE uniform interpolant bundled in Ont2clauses.jar is sometimes incomplete itself,
so 'missing' is reported but only 'unsound' and 'sampled_missing' are counted as failures
unless --strict is given.)
"""
import argparse
import concurrent.futures as cf
import glob
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
JAR = os.path.join(ROOT, "gemo", "jars", "Ont2clauses.jar")


def compile_oracle():
    """Compile the oracle into a cache directory keyed by the hash of its source and of the jar,
    so that different checkouts or versions never share stale classes."""
    import hashlib
    src = os.path.join(HERE, "oracle", "GeMoOracle.java")
    digest = hashlib.sha256()
    for path in (src, JAR):
        with open(path, "rb") as f:
            digest.update(f.read())
    out = os.path.join(tempfile.gettempdir(), "gemo-oracle-" + digest.hexdigest()[:16])
    if not os.path.exists(os.path.join(out, "GeMoOracle.class")):
        build = tempfile.mkdtemp(prefix="gemo-oracle-build-")
        subprocess.run(["javac", "-nowarn", "-cp", JAR, "-d", build, src], check=True,
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        try:
            os.replace(build, out)  # atomic publication
        except OSError:  # published concurrently by another run
            shutil.rmtree(build, ignore_errors=True)
    return out


def oracle(classes, ont, res, sig, subset=False):
    cmd = ["java", "-cp", JAR + os.pathsep + classes, "GeMoOracle", ont, res, sig] + (["--subset"] if subset else [])
    try:
        p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=600)
    except subprocess.TimeoutExpired:
        return {"oracle_error": "timeout"}
    last = p.stdout.decode("utf-8", "replace").strip().splitlines()
    for line in reversed(last):
        if line.startswith("{"):
            return json.loads(line)
    return {"oracle_error": "no output (result not parsable by OWL API?)"}


def gemo_process():
    """Run GeMo from this checkout: `python -m gemo` puts the working directory first on
    sys.path, before PYTHONPATH and installed packages, so the child runs in ROOT (all paths
    passed to it are absolute) and ROOT is also put first on PYTHONPATH."""
    env = dict(os.environ, PYTHONPATH=ROOT + os.pathsep + os.environ.get("PYTHONPATH", ""))
    return {"cwd": ROOT, "env": env}


def loaded_gemo():
    """Directory of the gemo package that the GeMo subprocesses import."""
    probe = "import os, gemo; print(os.path.dirname(os.path.abspath(gemo.__file__)))"
    p = subprocess.run([sys.executable, "-c", probe], stdout=subprocess.PIPE, check=True, **gemo_process())
    return p.stdout.decode().strip()


def run_case(owl, args, classes):
    name = os.path.splitext(os.path.basename(owl))[0]
    sig = os.path.splitext(owl)[0] + ".sig"
    work = tempfile.mkdtemp(prefix=f"gemo-suite-{name}-")
    gm = os.path.join(work, "gmStar.owl")
    dm = os.path.join(work, "dm.owl")
    summ = os.path.join(work, "summary.json")
    cmd = [sys.executable, "-m", "gemo", owl, sig, "-o", gm, "--summary", summ, "--timeout", str(args.timeout)]
    if args.dm:
        cmd += ["--deductive-module", dm]
    try:
        p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=args.timeout + 300,
                           **gemo_process())
        err = p.stderr.decode("utf-8", "replace")[-600:]
        code = p.returncode
    except subprocess.TimeoutExpired:
        return {"case": name, "status": "hard-timeout", "work": work}
    rec = {"case": name, "exit": code, "gemo": args.gemo_path}
    if os.path.exists(summ):
        rec["summary"] = json.load(open(summ))
    if code != 0 or not os.path.exists(gm):
        rec["status"] = "timeout" if code == 3 else "crash"
        rec["stderr"] = err
        rec["work"] = work  # kept for inspection
        return rec
    rec["gm_star"] = oracle(classes, owl, gm, sig)
    if args.dm:
        rec["dm"] = oracle(classes, owl, dm, sig, subset=True)
    bad = []
    for k in ("gm_star", "dm"):
        r = rec.get(k)
        if r is None:
            continue
        if "oracle_error" in r:
            bad.append(f"{k}:oracle_error")
            continue
        if r["unsound"]:
            bad.append(f"{k}:unsound")
        if r["sampled_missing"]:
            bad.append(f"{k}:sampled_missing")
        if r.get("not_in_O"):
            bad.append(f"{k}:not_in_O")
        if args.strict and r["missing"]:
            bad.append(f"{k}:lethe_missing")
    rec["status"] = "FAIL " + ",".join(bad) if bad else "ok"
    if not bad:
        shutil.rmtree(work, ignore_errors=True)
    else:
        rec["work"] = work
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cases", nargs="?")
    ap.add_argument("--generate", type=int)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--short-names", action="store_true")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--dm", action="store_true")
    ap.add_argument("--strict", action="store_true")
    ap.add_argument("--out")
    args = ap.parse_args()

    case_dir = os.path.abspath(args.cases) if args.cases else None
    generated_dir = None
    args.gemo_path = loaded_gemo()
    if os.path.realpath(args.gemo_path) != os.path.realpath(os.path.join(ROOT, "gemo")):
        sys.exit(f"run_suite: the GeMo subprocess imports {args.gemo_path}, not {ROOT}/gemo")
    print(f"gemo: {args.gemo_path}", flush=True)
    if args.generate:
        if not case_dir:
            case_dir = generated_dir = tempfile.mkdtemp(prefix="gemo-cases-")
        gen = [sys.executable, os.path.join(HERE, "gen_random.py"), case_dir, str(args.generate), str(args.seed)]
        if args.short_names:
            gen.append("--short-names")
        subprocess.run(gen, check=True)
    if not case_dir or not os.path.isdir(case_dir):
        sys.exit(f"run_suite: no such case directory: {case_dir}")
    owls = sorted(glob.glob(os.path.join(case_dir, "*.owl")),
                  key=lambda p: (len(p), p))
    unpaired = [o for o in owls if not os.path.exists(os.path.splitext(o)[0] + ".sig")]
    if unpaired:
        print("run_suite: ignoring .owl files without a .sig: " + " ".join(unpaired), file=sys.stderr)
    owls = [o for o in owls if o not in unpaired]
    if not owls:
        sys.exit(f"run_suite: no CASE.owl/CASE.sig pairs in {case_dir}")
    classes = compile_oracle()

    results = []
    with cf.ThreadPoolExecutor(args.jobs) as ex:
        for rec in ex.map(lambda o: run_case(o, args, classes), owls):
            results.append(rec)
            if rec["status"] != "ok":
                print(json.dumps(rec)[:1500], flush=True)
    counts = {}
    for r in results:
        key = r["status"].split(" ")[0]
        counts[key] = counts.get(key, 0) + 1
    print(f"cases: {len(results)}  " + "  ".join(f"{k}: {v}" for k, v in sorted(counts.items())))
    if args.out:
        with open(args.out, "w") as f:
            for r in results:
                f.write(json.dumps(r) + "\n")
    all_ok = counts.get("ok", 0) == len(results)
    if generated_dir:
        if all_ok:
            shutil.rmtree(generated_dir, ignore_errors=True)
        else:
            print(f"generated cases kept in {generated_dir}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
