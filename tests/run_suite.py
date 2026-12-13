"""Semantic regression suite for GeMo.

    python tests/run_suite.py CASE_DIR [--jobs 8] [--timeout 120] [--dm] [--gm] [--out RESULTS.jsonl]
    python tests/run_suite.py --generate N --seed S [--short-names | --hard] ...

For every CASE.owl / CASE.sig pair in CASE_DIR (not in its subdirectories, which may hold
imported ontologies), runs `python -m gemo` and checks the results with the HermiT/LETHE
oracle tests/oracle/GeMoOracle.java (compiled on first use):
  * gm*  : O |= gm* (sound) and gm* |= every sampled Sigma-entailment of O and LETHE's UI;
  * gm   : with --gm, the same checks for gm (--general-module);
  * dm   : with --dm, dm subset of O (its logical axioms, and also all of its axioms, exactly,
           declarations and annotation axioms included), and the same entailment checks;
  * each result must entail every ALC Sigma-axiom of O itself (imports included).
A case fails if GeMo crashes/times out or the oracle reports unsound / lost entailments.
GeMo is always run from this checkout (whatever the caller's working directory); the
directory of the gemo package that was run is printed and stored in every --out record.
(The LETHE uniform interpolant bundled in Ont2clauses.jar is sometimes incomplete itself,
so 'missing' is reported but counted as a failure only with --strict, or, in every mode, for
an axiom of LETHE's that the oracle confirms O to entail (missing_confirmed; one it could not
check, missing_unresolved, makes the case "INCONCLUSIVE ..."). A LETHE check that did not complete -- ui_status ui_timeout,
ui_error:* or ui_has_fresh_names -- is counted as "LETHE inconclusive" in the totals; with
--strict such a case is not a pass: its status is "INCONCLUSIVE ...". So is a dm whose
subset check the oracle could not decide: subset_search_incomplete with a positive count.)
"""
import argparse
import concurrent.futures as cf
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
    # the oracle prints its report as one line of pure ASCII JSON; split only at LF (not at
    # the other line boundaries of str.splitlines, such as U+2028, which may occur in output
    # of other code) and take the last line that is a well-formed report
    lines = p.stdout.decode("utf-8", "replace").split("\n")
    for line in reversed(lines):
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            rec = json.loads(line)
        except ValueError as e:
            return {"oracle_error": f"malformed report ({e}): {line[:300]}"}
        if isinstance(rec, dict) and "unsound" in rec:
            return rec
    return {"oracle_error": f"no output (exit {p.returncode}; result not parsable by OWL API?)"}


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


def run_group(cmd, timeout, **kw):
    """Run cmd in a process group (session) of its own; (exit code, stdout, stderr), or
    (None, ...) after the time-out, once every process of the group is stopped: SIGTERM (GeMo
    then stops its JVMs itself), SIGKILL to what is left after a grace period. On Windows the
    whole process tree is killed at once, while its root is still alive (taskkill /T finds the
    descendants through it; terminating the root alone would leave its JVMs running).
    (subprocess.run would kill the GeMo process only, leaving its JVMs running.)"""
    import signal
    posix = os.name == "posix"
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=posix, **kw)
    try:
        out, err = p.communicate(timeout=timeout)
        return p.returncode, out, err
    except subprocess.TimeoutExpired:
        pass

    cleanup = b""
    if not posix:
        try:   # (bounded, and the root is killed below also if taskkill cannot run)
            code = subprocess.run(["taskkill", "/F", "/T", "/PID", str(p.pid)], stdout=subprocess.DEVNULL,
                                  stderr=subprocess.DEVNULL, timeout=30).returncode
        except (OSError, subprocess.SubprocessError) as e:
            code = e
        if code != 0:
            # the descendants (JVMs) may still run: said in the result, not hidden
            cleanup = f"\nrun_suite: taskkill failed ({code}): processes of the case may still run".encode()
            print(f"run_suite: warning: could not stop the process tree of {p.pid} (taskkill: {code}); "
                  "processes of the case may still run", file=sys.stderr, flush=True)
        try:
            p.kill()   # (if taskkill could not)
        except OSError:
            pass
    else:
        def kill(sig):
            try:
                os.killpg(p.pid, sig)
            except (ProcessLookupError, PermissionError, OSError):
                pass

        kill(signal.SIGTERM)
        try:
            p.wait(timeout=10)
        except subprocess.TimeoutExpired:
            pass
        kill(signal.SIGKILL)   # JVMs that outlived GeMo, or GeMo itself
    try:
        out, err = p.communicate(timeout=10)
    except subprocess.TimeoutExpired:
        out, err = b"", b""
    return None, out, err + cleanup


def work_dir(name):
    """A new directory for the files of a case: its name holds at most 40 characters of the case
    name and a hash of it (a long case name does not exceed the file name limit)."""
    import hashlib
    digest = hashlib.sha256(name.encode("utf-8", "surrogateescape")).hexdigest()[:10]
    return tempfile.mkdtemp(prefix=f"gemo-suite-{name[:40]}-{digest}-")


def run_case_safely(owl, args, classes):
    """run_case; an exception (e.g. the case files cannot be read) is the case's result."""
    try:
        return run_case(owl, args, classes)
    except Exception as e:
        return {"case": os.path.splitext(os.path.basename(owl))[0], "status": f"error {type(e).__name__}: {e}"}


def run_case(owl, args, classes):
    name = os.path.splitext(os.path.basename(owl))[0]
    sig = os.path.splitext(owl)[0] + ".sig"
    work = work_dir(name)
    gm = os.path.join(work, "gmStar.owl")
    dm = os.path.join(work, "dm.owl")
    gm_plain = os.path.join(work, "gm.owl")
    summ = os.path.join(work, "summary.json")
    cmd = [sys.executable, "-m", "gemo", owl, sig, "-o", gm, "--summary", summ, "--timeout", str(args.timeout)]
    if args.dm:
        cmd += ["--deductive-module", dm]
    if args.gm:
        cmd += ["--general-module", gm_plain]
    code, out, err = run_group(cmd, args.timeout + 300, **gemo_process())
    if code is None:
        return {"case": name, "status": "hard-timeout", "work": work, "stderr": err.decode("utf-8", "replace")[-600:]}
    err = err.decode("utf-8", "replace")[-600:]
    rec = {"case": name, "exit": code, "gemo": args.gemo_path}
    if os.path.exists(summ):
        try:
            with open(summ, encoding="utf-8") as f:
                rec["summary"] = json.load(f)
        except ValueError as e:  # a malformed summary is recorded, it does not abort the suite
            rec["summary"] = {"unreadable": str(e)}
    if code != 0 or not os.path.exists(gm):
        rec["status"] = "timeout" if code == 3 else "crash"
        rec["stderr"] = err
        rec["work"] = work  # kept for inspection
        return rec
    rec["gm_star"] = oracle(classes, owl, gm, sig)
    if args.gm:
        rec["gm"] = oracle(classes, owl, gm_plain, sig) if os.path.exists(gm_plain) else \
            {"oracle_error": "gm not written"}
    if args.dm:
        rec["dm"] = oracle(classes, owl, dm, sig, subset=True) if os.path.exists(dm) else \
            {"oracle_error": "dm not written"}
    bad, inconclusive, undecided = [], [], []
    for k in ("gm_star", "gm", "dm"):
        r = rec.get(k)
        if r is None:
            continue
        if "oracle_error" in r:
            bad.append(f"{k}:oracle_error")
            continue
        fields = ("unsound", "sampled_missing", "sigma_axioms_missing", "missing_confirmed", "missing_unresolved")
        if not all(isinstance(r.get(f), int) for f in fields):   # (an oracle without these checks)
            bad.append(f"{k}:oracle_error")
            continue
        if r["unsound"]:
            bad.append(f"{k}:unsound")
        if r["sampled_missing"]:
            bad.append(f"{k}:sampled_missing")
        if r["sigma_axioms_missing"]:
            bad.append(f"{k}:sigma_axiom_missing")
        if r["missing_confirmed"]:
            bad.append(f"{k}:lethe_missing_confirmed")
        if r["missing_unresolved"]:
            undecided.append(f"{k}:lethe_missing_unresolved")
        if k == "dm":
            # with subset_search_incomplete the counts are upper bounds: a positive one is
            # undecided (the anonymous-individual search was cut short), not a failure
            for field in ("not_in_O", "not_in_O_all_axioms"):
                if r.get(field) != 0:
                    if r.get("subset_search_incomplete") and isinstance(r.get(field), int):
                        undecided.append(f"{k}:{field}?")
                    else:
                        bad.append(f"{k}:{field}")
        if args.strict and r["missing"]:
            bad.append(f"{k}:lethe_missing")
        if lethe_inconclusive(r):
            inconclusive.append(f"{k}:{r['ui_status']}")
    if inconclusive:
        rec["lethe_inconclusive"] = inconclusive
    if bad:
        rec["status"] = "FAIL " + ",".join(bad)
    elif undecided:
        rec["status"] = "INCONCLUSIVE " + ",".join(undecided)
    elif args.strict and inconclusive:
        rec["status"] = "INCONCLUSIVE " + ",".join(inconclusive)
    else:
        rec["status"] = "ok"
    if rec["status"] == "ok":
        shutil.rmtree(work, ignore_errors=True)
    else:
        rec["work"] = work
    return rec


def lethe_inconclusive(r):
    """True if the oracle's LETHE check did not complete (no uniform interpolant, or one with
    fresh names), so that its 'missing' count of 0 certifies nothing. The inconsistent cases
    are decided without LETHE."""
    return r.get("ui_status") not in ("ok", "inconsistent_O", "inconsistent_result")


def case_files(case_dir):
    """The CASE.owl files of case_dir that have a CASE.sig, in natural order, and the others.
    The directory is listed directly (its name is never used as a glob pattern)."""
    with os.scandir(case_dir) as it:
        owls = [e.path for e in it if e.name.endswith(".owl") and e.is_file()]
    owls.sort(key=lambda p: (len(p), p))
    unpaired = [o for o in owls if not os.path.isfile(os.path.splitext(o)[0] + ".sig")]
    return [o for o in owls if o not in unpaired], unpaired


def case_directory(path):
    """The case directory path, resolved through the file system ("link/../x" is x next to the
    link's target); the path as given must name an existing directory (os.path.realpath alone
    is not strict: missing/../cases would become cases), and the resolved path the same one.
    Exits with a message if not."""
    try:
        st = os.stat(path)
        real = os.path.realpath(path)
        st_real = os.stat(real)
    except OSError as e:
        sys.exit(f"run_suite: no such case directory: {path} ({e.strerror})")
    import stat as stat_
    if not stat_.S_ISDIR(st.st_mode) or (st.st_dev, st.st_ino) != (st_real.st_dev, st_real.st_ino):
        sys.exit(f"run_suite: no such case directory: {path}")
    return real


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cases", nargs="?")
    ap.add_argument("--generate", type=int)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--short-names", action="store_true")
    ap.add_argument("--hard", action="store_true", help="generate hard inputs (gen_random.py --hard)")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--dm", action="store_true")
    ap.add_argument("--gm", action="store_true", help="also request and check gm (--general-module)")
    ap.add_argument("--strict", action="store_true")
    ap.add_argument("--out")
    args = ap.parse_args()
    if not 0 <= args.timeout <= 1000000:   # (gemo.api.MAX_TIMEOUT; 0: no limit)
        ap.error("--timeout must be from 0 to 1000000 seconds")

    report = None
    if args.out:
        # created now, as a new file (never one that exists: a case, an imported document, an
        # earlier report), so that a name that is taken stops the suite before it runs
        try:
            report = open(args.out, "x", encoding="utf-8")
        except OSError as e:
            sys.exit(f"run_suite: cannot create the report {args.out} (it must be a new file): {e.strerror}")

    case_dir = generated_dir = None
    if args.cases:
        if args.generate and not os.path.lexists(args.cases):
            os.makedirs(args.cases)
        case_dir = case_directory(args.cases)
    args.gemo_path = loaded_gemo()
    if os.path.realpath(args.gemo_path) != os.path.realpath(os.path.join(ROOT, "gemo")):
        sys.exit(f"run_suite: the GeMo subprocess imports {args.gemo_path}, not {ROOT}/gemo")
    print(f"gemo: {args.gemo_path}", flush=True)
    if args.generate:
        if not args.cases:
            case_dir = generated_dir = tempfile.mkdtemp(prefix="gemo-cases-")
        gen = [sys.executable, os.path.join(HERE, "gen_random.py"), case_dir, str(args.generate), str(args.seed)]
        if args.short_names:
            gen.append("--short-names")
        if args.hard:
            gen.append("--hard")
        if subprocess.run(gen).returncode != 0:
            sys.exit("run_suite: generating the cases failed")
    if not case_dir or not os.path.isdir(case_dir):
        sys.exit(f"run_suite: no such case directory: {case_dir}")
    owls, unpaired = case_files(case_dir)
    if unpaired:
        print("run_suite: ignoring .owl files without a .sig: " + " ".join(unpaired), file=sys.stderr)
    if not owls:
        sys.exit(f"run_suite: no CASE.owl/CASE.sig pairs in {case_dir}")
    classes = compile_oracle()

    results = []
    with cf.ThreadPoolExecutor(args.jobs) as ex:
        for rec in ex.map(lambda o: run_case_safely(o, args, classes), owls):
            results.append(rec)
            if rec["status"] != "ok":
                print(json.dumps(rec)[:1500], flush=True)
    counts = {}
    for r in results:
        key = r["status"].split(" ")[0]
        counts[key] = counts.get(key, 0) + 1
    inconclusive = sum(1 for r in results if r.get("lethe_inconclusive"))
    print(f"cases: {len(results)}  " + "  ".join(f"{k}: {v}" for k, v in sorted(counts.items()))
          + f"  (LETHE inconclusive: {inconclusive})")
    if report is not None:
        with report:
            for r in results:
                report.write(json.dumps(r) + "\n")
    all_ok = counts.get("ok", 0) == len(results)
    if generated_dir:
        if all_ok:
            shutil.rmtree(generated_dir, ignore_errors=True)
        else:
            print(f"generated cases kept in {generated_dir}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
