"""Regression tests for the input/output defects of the eighth audit round (group io).

Run with:  python -m pytest tests   (needs Java on the PATH)
"""
import importlib.util
import json
import logging
import os
import runpy
import shutil
import subprocess
import sys
import threading
import time
from types import SimpleNamespace

import pytest

from gemo import cli as gemo_cli

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
F = "Ontology(\n SubClassOf(<urn:A> <urn:B>)\n)\n"
F_SIG = "urn:A urn:B\n\n"
posix_only = pytest.mark.skipif(os.name != "posix", reason="POSIX shell, symbolic links and FIFOs")


def write(path, text):
    with open(path, "w", encoding="utf-8", newline="") as f:
        f.write(text)
    return str(path)


def env(**changes):
    e = dict(os.environ, PYTHONPATH=ROOT + os.pathsep + os.environ.get("PYTHONPATH", ""))
    e.pop("PYTHONHASHSEED", None)   # (the command line once re-executed itself when it was unset)
    e.update(changes)
    return e


def run(cmd, cwd, **kw):
    kw.setdefault("stdout", subprocess.PIPE)
    kw.setdefault("stderr", subprocess.PIPE)
    kw.setdefault("timeout", 300)
    return subprocess.run(cmd, cwd=str(cwd), env=kw.pop("env", env()), **kw)


def load_run_suite():
    spec = importlib.util.spec_from_file_location("run_suite_r8", os.path.join(HERE, "run_suite.py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# ---------------------------------------------------------------- the command line is not re-executed

def test_main_returns_to_its_host(tmp_path):
    # io#5: main() called by a Python program returns to it (no process replacement), and the
    # program's buffered writes and exit status survive
    o, s = write(tmp_path / "o.owl", F), write(tmp_path / "s.sig", F_SIG)
    code = ("import sys\nfrom gemo.cli import main\n"
            "with open('journal.txt', 'w') as f:\n    f.write('saved\\n')\n    status = main()\n"
            "raise SystemExit(42 if status == 0 else 7)\n")
    p = run([sys.executable, "-c", code, o, s, "-o", str(tmp_path / "out.owl")], tmp_path)
    assert p.returncode == 42, p.stderr.decode()
    assert (tmp_path / "journal.txt").read_text() == "saved\n"
    assert "SubClassOf(<urn:A> <urn:B>)" in (tmp_path / "out.owl").read_text()
    assert not hasattr(gemo_cli, "_fixed_hash_seed")


@posix_only
def test_closed_standard_streams(tmp_path):
    # io#1 / alg#2: with PYTHONHASHSEED unset, a closed standard output and the standard error
    # appended to the ontology: exit 2, the ontology unchanged (the re-execution's flush raised
    # AttributeError, whose traceback went into O.owl); a closed standard error: a normal run;
    # '-o -' with a closed standard output: a controlled error, no traceback
    o, s = write(tmp_path / "o.owl", F), write(tmp_path / "s.sig", F_SIG)
    py = f"'{sys.executable}' -m gemo"
    p = run(f"{py} o.owl s.sig -o out.owl 1>&- 2>>o.owl", tmp_path, shell=True)
    assert p.returncode == 2 and (tmp_path / "o.owl").read_text() == F
    p = run(f"{py} o.owl s.sig -o out.owl 2>&-", tmp_path, shell=True)
    assert p.returncode == 0 and "SubClassOf" in (tmp_path / "out.owl").read_text()
    p = run(f"{py} o.owl s.sig -o - 1>&-", tmp_path, shell=True)
    err = p.stderr.decode()
    assert p.returncode == 1 and "standard output is closed" in err and "Traceback" not in err, err


def test_main_py_reads_the_command_line_like_python_m_gemo(monkeypatch):
    # alg#3: the compatibility entry point calls main() as the installed command does
    calls = []
    monkeypatch.setattr(gemo_cli, "main", lambda *a, **k: calls.append((a, k)) or 0)
    with pytest.raises(SystemExit):
        runpy.run_path(os.path.join(ROOT, "main.py"), run_name="__main__")
    assert calls == [((), {})]


def test_optimised_interpreter(tmp_path):
    # io#7 / alg#8: python -OO removes __doc__, from which the parser took its texts
    o, s = write(tmp_path / "o.owl", F), write(tmp_path / "s.sig", F_SIG)
    p = run([sys.executable, "-OO", "-m", "gemo", o, s, "-o", str(tmp_path / "out.owl")], tmp_path)
    assert p.returncode == 0, p.stderr.decode()
    p = run([sys.executable, "-m", "gemo", "--help"], tmp_path, env=env(PYTHONOPTIMIZE="2"))
    assert p.returncode == 0 and b"general module" in p.stdout


# ---------------------------------------------------------------- the document IRI of the ontology

RDF_ROOT = """<rdf:RDF
 xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#"
 xmlns:owl="http://www.w3.org/2002/07/owl#">
 <owl:Ontology rdf:about="urn:root">
  <owl:imports rdf:resource="child.owl"/>
 </owl:Ontology>
</rdf:RDF>
"""


@posix_only
def test_relative_import_resolves_against_the_supplied_path(tmp_path):
    # alg#1: view/root.owl is a symbolic link to back/root.owl, whose relative import child.owl
    # is view/child.owl for the path given (as for the oracle, or any OWL API reader), not
    # back/child.owl; GeMo read back/child.owl (B SubClassOf A: unsound, dm outside O, and
    # view/child.owl unprotected)
    (tmp_path / "back").mkdir()
    (tmp_path / "view").mkdir()
    write(tmp_path / "back" / "root.owl", RDF_ROOT)
    write(tmp_path / "view" / "child.owl", "Ontology(<urn:child> SubClassOf(<urn:A> <urn:B>))\n")
    write(tmp_path / "back" / "child.owl", "Ontology(<urn:child> SubClassOf(<urn:B> <urn:A>))\n")
    os.symlink(os.path.join("..", "back", "root.owl"), tmp_path / "view" / "root.owl")
    s = write(tmp_path / "o.sig", F_SIG)
    p = run([sys.executable, "-m", "gemo", "view/root.owl", s, "-o", "m.owl", "--general-module", "g.owl",
             "--deductive-module", "d.owl"], tmp_path)
    assert p.returncode == 0, p.stderr.decode()
    for name in ("m.owl", "g.owl", "d.owl"):
        text = (tmp_path / name).read_text()
        assert "SubClassOf(<urn:A> <urn:B>)" in text and "SubClassOf(<urn:B> <urn:A>)" not in text, name
    # the import of the supplied path is a document of the input: never overwritten
    p = run([sys.executable, "-m", "gemo", "view/root.owl", s, "-o", "view/child.owl"], tmp_path)
    assert p.returncode == 1 and "document of the input" in p.stderr.decode()
    assert "<urn:A> <urn:B>" in (tmp_path / "view" / "child.owl").read_text()


# ---------------------------------------------------------------- named pipes, one reader in turn

@posix_only
@pytest.mark.parametrize("timeout", [None, "60"])
def test_fifos_read_one_after_the_other(tmp_path, timeout):
    # io#9 / alg#4: cat star.pipe plain.pipe: GeMo opened both pipes before writing either, the
    # reader waited for the end of the first: a deadlock (a time-out with --timeout)
    o, s = write(tmp_path / "o.owl", F), write(tmp_path / "s.sig", F_SIG)
    star, plain = tmp_path / "star.pipe", tmp_path / "plain.pipe"
    os.mkfifo(star)
    os.mkfifo(plain)
    got = []

    def reader():
        for path in (star, plain):
            with open(path, encoding="utf-8") as f:
                got.append(f.read())

    t = threading.Thread(target=reader, daemon=True)
    t.start()
    cmd = [sys.executable, "-m", "gemo", o, s, "-o", str(star), "--general-module", str(plain),
           "--summary", str(tmp_path / "sum.json")] + (["--timeout", timeout] if timeout else [])
    try:
        p = run(cmd, tmp_path, timeout=120)
    finally:
        for path in (star, plain):   # (unblock the reader if GeMo did not open a pipe)
            if t.is_alive():
                try:
                    fd = os.open(path, os.O_WRONLY | os.O_NONBLOCK)
                    os.close(fd)
                except OSError:
                    pass
    t.join(10)
    assert p.returncode == 0, p.stderr.decode()
    assert len(got) == 2 and all("SubClassOf(<urn:A> <urn:B>)" in g for g in got)
    assert json.loads((tmp_path / "sum.json").read_text())["status"] == "ok"


@posix_only
def test_fifo_is_still_protected(tmp_path):
    # a named pipe that is an input stays refused, though it is opened only when its turn comes
    o, s = write(tmp_path / "o.owl", F), write(tmp_path / "s.sig", F_SIG)
    pipe = tmp_path / "x.pipe"
    os.mkfifo(pipe)
    os.symlink("x.pipe", tmp_path / "y.pipe")
    p = run([sys.executable, "-m", "gemo", o, s, "-o", str(pipe), "--general-module", str(tmp_path / "y.pipe"),
             "--timeout", "30"], tmp_path)
    assert p.returncode == 2 and b"different destinations" in p.stderr
    with pytest.raises(gemo_cli._Refused):
        gemo_cli._publish([("output", str(pipe), "x")], {gemo_cli._input_identity(str(pipe))}, [], False,
                          time.monotonic() + 5)


# ---------------------------------------------------------------- overlapping in-process calls

def test_overlapping_main_calls_run_one_at_a_time(tmp_path, monkeypatch):
    # io#2: two threads calling main() restored the process-wide logging state and sys.stderr
    # in the wrong order; the calls now run one at a time, and the state is restored at the end
    o, s = write(tmp_path / "o.owl", F), write(tmp_path / "s.sig", F_SIG)
    state = {"active": 0, "max": 0}
    lock = threading.Lock()

    def fake(*args, **kwargs):
        with lock:
            state["active"] += 1
            state["max"] = max(state["max"], state["active"])
        time.sleep(0.5)
        with lock:
            state["active"] -= 1
        raise ValueError("stop here")

    monkeypatch.setattr(gemo_cli, "compute_general_module", fake)
    logger = logging.getLogger("gemo")
    before = (logger.handlers[:], logger.propagate, logger.level, sys.stderr)
    codes = []
    threads = [threading.Thread(target=lambda i=i: codes.append(gemo_cli.main([o, s, "-o", str(tmp_path / f"{i}.owl")])))
               for i in range(2)]
    for t in threads:
        t.start()
    for t in threads:
        t.join(60)
    assert codes == [1, 1] and state["max"] == 1
    assert (logger.handlers[:], logger.propagate, logger.level, sys.stderr) == before


# ---------------------------------------------------------------- oracle and suite runner

W_OWL = "Ontology(\n SubClassOf(\n  ObjectIntersectionOf(<urn:A> <urn:B> <urn:C>)\n  <urn:D>\n )\n)\n"
W_SIG = "urn:A urn:B urn:C urn:D\n\n"


@pytest.mark.skipif(not shutil.which("javac"), reason="javac not available")
def test_suite_fails_a_result_missing_a_sigma_axiom_of_O(tmp_path):
    # io#10 / alg#5: the empty ontology loses A and B and C SubClassOf D; every sampled axiom has
    # at most three names and stays undetected, and LETHE's evidence was ignored without
    # --strict: the default suite passed it
    rs = load_run_suite()
    owl = write(tmp_path / "w.owl", W_OWL)
    write(tmp_path / "w.sig", W_SIG)

    def wrong(cmd, *args, **kwargs):
        write(cmd[cmd.index("-o") + 1], "Ontology()\n")
        return 0, b"", b""

    rs.run_group = wrong
    args = SimpleNamespace(dm=False, gm=False, timeout=120, gemo_path="gemo", strict=False)
    rec = rs.run_case(owl, args, rs.compile_oracle())
    assert rec["status"].startswith("FAIL") and "gm_star:sigma_axiom_missing" in rec["status"], rec
    assert rec["gm_star"]["sigma_axioms_missing"] == 1 and rec["gm_star"]["missing_confirmed"] == 1
    # the correct result passes, and an oracle record without the new checks is an error
    rs.run_group = lambda cmd, *a, **k: (write(cmd[cmd.index("-o") + 1], W_OWL), (0, b"", b""))[1]
    assert rs.run_case(owl, args, rs.compile_oracle())["status"] == "ok"
    rs.oracle = lambda *a, **k: {"unsound": 0, "missing": 0, "sampled_missing": 0, "ui_status": "ok"}
    assert rs.run_case(owl, args, "classes")["status"] == "FAIL gm_star:oracle_error"


@posix_only
def test_generation_never_overwrites_a_case(tmp_path):
    # io#3 / alg#6: generating into a directory with case0.owl -> ../o.owl replaced o.owl
    o = write(tmp_path / "o.owl", F)
    (tmp_path / "cases").mkdir()
    os.symlink(os.path.join("..", "o.owl"), tmp_path / "cases" / "case0.owl")
    write(tmp_path / "cases" / "case0.sig", F_SIG)
    for extra in ([], ["--hard"]):
        p = run([sys.executable, os.path.join(HERE, "gen_random.py"), "cases", "1", "1"] + extra, tmp_path)
        assert p.returncode != 0 and b"refusing to overwrite" in p.stderr
    assert open(o).read() == F and (tmp_path / "cases" / "case0.sig").read_text() == F_SIG
    p = run([sys.executable, os.path.join(HERE, "run_suite.py"), "cases", "--generate", "1", "--seed", "1"], tmp_path)
    assert p.returncode != 0 and open(o).read() == F
    # a fresh directory is generated as before
    p = run([sys.executable, os.path.join(HERE, "gen_random.py"), "fresh", "3", "1", "--hard"], tmp_path)
    assert p.returncode == 0 and len([n for n in os.listdir(tmp_path / "fresh") if n.endswith(".sig")]) == 3


def test_suite_report_must_be_a_new_file(tmp_path):
    # io#4 / alg#6: --out naming a case (here a hard link to it) replaced the case by the report
    (tmp_path / "cases").mkdir()
    case = write(tmp_path / "cases" / "x.owl", F)
    write(tmp_path / "cases" / "x.sig", F_SIG)
    os.link(case, tmp_path / "report.jsonl")
    p = run([sys.executable, os.path.join(HERE, "run_suite.py"), "cases", "--out", "report.jsonl"], tmp_path)
    assert p.returncode != 0 and b"must be a new file" in p.stderr
    assert open(case).read() == F
