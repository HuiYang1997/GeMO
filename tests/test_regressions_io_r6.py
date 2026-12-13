"""Regression tests for the input/output defects of the sixth audit round (group io).

Run with:  python -m pytest tests   (needs Java on the PATH)
"""
import json
import os
import shutil
import subprocess
import sys
import threading
import time

import pytest

from gemo import api as gemo_api
from gemo import cli as gemo_cli
from gemo.hypergraph_ont import CLAUSES_JAR

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
F = "Ontology(\n SubClassOf(<urn:A> <urn:B>)\n)\n"
F_SIG = "urn:A urn:B\n\n"
posix_only = pytest.mark.skipif(os.name != "posix", reason="POSIX file names, pipes, FIFOs and devices")


def write(path, text, mode="w"):
    with open(path, mode, encoding="utf-8", newline="") as f:
        f.write(text)
    return str(path)


def env():
    return dict(os.environ, PYTHONPATH=ROOT + os.pathsep + os.environ.get("PYTHONPATH", ""))


def cli(args, cwd, **kw):
    kw.setdefault("stdout", subprocess.PIPE)
    kw.setdefault("stderr", subprocess.PIPE)
    kw.setdefault("timeout", 300)
    return subprocess.run([sys.executable, "-m", "gemo"] + args, cwd=str(cwd), env=env(), **kw)


def importing(tmp_path):
    """root.owl importing child.owl (F), and the signature s.sig."""
    child = write(tmp_path / "child.owl", F)
    root = write(tmp_path / "root.owl", "Ontology(\n Import(<" + "file://" + ("" if child.startswith("/") else "/")
                 + child.replace(os.sep, "/") + ">)\n)\n")
    sig = write(tmp_path / "s.sig", F_SIG)
    return root, child, sig


# ---------------------------------------------------------------- the standard error

def test_diagnostics_never_reach_a_document_whose_imports_are_not_known(tmp_path):
    # io#1: the diagnostics held back while the imports closure was unknown were written when
    # the run stopped early (time-out, missing file) or the arguments did not parse
    root, child, sig = importing(tmp_path)
    for args in (["root.owl", "s.sig", "-o", "r.owl", "--timeout", "0.000001"],
                 ["root.owl", "missing.sig"],
                 ["root.owl", "s.sig", "--bogus"]):
        with open(child, "ab") as stream:
            p = cli(args, tmp_path, stderr=stream)
        assert p.returncode in (1, 2, 3), args
        assert open(child, encoding="utf-8").read() == F, args
    # an ordinary log file (empty when the run starts: 2>log) still gets them
    with open(tmp_path / "log.txt", "wb") as stream:
        assert cli(["root.owl", "missing.sig"], tmp_path, stderr=stream).returncode == 1
    assert "file not found" in (tmp_path / "log.txt").read_text()


MOVE_DRIVER = """
import os, sys
import gemo.api as api
src, dst = sys.argv[1], sys.argv[2]
normalise = api.normalise
def moved(*a, **k):   # the snapshot has read the input: move the imported document away
    os.rename(src, dst)
    return normalise(*a, **k)
api.normalise = moved
from gemo.cli import main
sys.exit(main(sys.argv[3:]))
"""


@posix_only
def test_moved_import_that_is_the_standard_error_gets_no_diagnostics(tmp_path):
    # io#2: keys - {err} also removed the identity of the imported file read, if it was the
    # standard error; moved away after the snapshot, it got the diagnostics
    root, child, sig = importing(tmp_path)
    saved = str(tmp_path / "saved.owl")
    with open(child, "ab") as stream:
        p = subprocess.run([sys.executable, "-c", MOVE_DRIVER, child, saved, "root.owl", "s.sig", "-o", "r.owl"],
                           cwd=str(tmp_path), env=env(), stdout=subprocess.PIPE, stderr=stream, timeout=300)
    assert p.returncode == 1
    assert open(saved, encoding="utf-8").read() == F
    assert not (tmp_path / "r.owl").exists()


@posix_only
def test_standard_error_and_an_output_are_not_one_pipe(tmp_path):
    # io#16: only a regular file counted as the file of the standard error; --summary - with
    # 2>&1 mixed the diagnostics into the JSON
    write(tmp_path / "o.owl", F)
    write(tmp_path / "s.sig", F_SIG)
    p = cli(["o.owl", "s.sig", "-o", "r.owl", "--summary", "-"], tmp_path, stderr=subprocess.STDOUT)
    assert p.returncode == 2 and b"the file of the standard error" in p.stdout
    assert not (tmp_path / "r.owl").exists()
    # separate pipes are fine
    p = cli(["o.owl", "s.sig", "-o", "r.owl", "--summary", "-"], tmp_path)
    assert p.returncode == 0 and json.loads(p.stdout)["status"] == "ok"


@posix_only
def test_closed_standard_error(tmp_path):
    # io#17: with descriptor 2 closed (sys.stderr None) the final diagnostic raised AttributeError
    write(tmp_path / "o.owl", F)
    write(tmp_path / "s.sig", F_SIG)
    p = cli(["o.owl", "s.sig", "-o", "r.owl"], tmp_path, stderr=None, preexec_fn=lambda: os.close(2))
    assert p.returncode == 0
    assert "SubClassOf" in (tmp_path / "r.owl").read_text()


def full_pipe():
    r, w = os.pipe()
    os.set_blocking(w, False)
    try:
        while True:
            os.write(w, b"x" * 4096)
    except BlockingIOError:
        pass
    os.set_blocking(w, True)
    return r, w


@posix_only
def test_blocked_diagnostic_does_not_take_the_time_of_the_results(tmp_path):
    # io#15: the diagnostic before the results (the workspace kept) waited for a full stderr
    # pipe until the time limit had passed, and the results were then refused (exit 3)
    write(tmp_path / "o.owl", F)
    write(tmp_path / "s.sig", F_SIG)
    r, w = full_pipe()
    try:
        p = cli(["o.owl", "s.sig", "-o", "r.owl", "--keep-workspace", "work", "--timeout", "8"], tmp_path, stderr=w)
    finally:
        os.close(r)
        os.close(w)
    assert p.returncode == 0
    assert "SubClassOf" in (tmp_path / "r.owl").read_text()


class _LyingPoll:
    """A poll that finds every descriptor writable: what a poll sees when another writer of the
    pipe takes the space before the write (and how Windows, without poll, behaves)."""

    def register(self, fd, events):
        self.fd = fd

    def poll(self, timeout=None):
        import select
        return [(self.fd, select.POLLOUT)]


@posix_only
def test_write_with_a_deadline_never_blocks(tmp_path, monkeypatch):
    # io#14: between poll() and write() another writer could fill the pipe (and Windows has no
    # poll): the write itself blocked; now a writer thread is abandoned at the deadline
    import select
    monkeypatch.setattr(select, "poll", _LyingPoll, raising=False)
    r, w = full_pipe()
    outcome = []

    def run():
        try:
            gemo_cli._write_all(w, b"result" * 100000, False, time.monotonic() + 0.5)
        except gemo_cli._WriteTimeout:
            outcome.append("timeout")

    try:
        t = threading.Thread(target=run, daemon=True)
        t.start()
        t.join(10)
        assert outcome == ["timeout"], "the write blocked past the deadline"
    finally:
        os.close(r)
        if not t.is_alive():
            os.close(w)


def test_huge_finite_timeout_is_refused_cleanly(tmp_path):
    # alg#16: --timeout 1e308 passed the check and overflowed in poll() (traceback)
    write(tmp_path / "o.owl", F)
    write(tmp_path / "s.sig", F_SIG)
    p = cli(["o.owl", "s.sig", "-o", "r.owl", "--timeout", "1e308"], tmp_path)
    assert p.returncode == 2 and b"--timeout" in p.stderr and b"Traceback" not in p.stderr
    with pytest.raises(ValueError):
        gemo_api.check_timeout(1e308)
    assert gemo_api.check_timeout(gemo_api.MAX_TIMEOUT) == gemo_api.MAX_TIMEOUT


def test_failed_summary_on_the_stderr_input_path_is_an_error(tmp_path):
    # io#24: the summary written when the standard error is an input file was not checked
    o = write(tmp_path / "o.owl", F)
    write(tmp_path / "s.sig", F_SIG)
    with open(o, "ab") as stream:
        p = cli(["o.owl", "s.sig", "--summary", "missing-dir/report.json"], tmp_path, stderr=stream)
    assert p.returncode == 1
    assert open(o, encoding="utf-8").read() == F


# ---------------------------------------------------------------- publishing the results

@posix_only
def test_failure_does_not_remove_the_result_of_another_run(tmp_path):
    # io#6: a run created its (empty) outputs when it opened them; another run then wrote its
    # result into that file, which the first run removed (same inode) when it timed out
    shared, fifo = str(tmp_path / "shared.owl"), str(tmp_path / "gate.fifo")
    os.mkfifo(fifo)
    failed = []

    def first():
        try:
            gemo_cli._publish([("output", shared, "first"), ("--general-module", fifo, "x")], set(), [], False,
                              time.monotonic() + 1.5)
        except gemo_cli._WriteTimeout:
            failed.append(True)

    t = threading.Thread(target=first)
    t.start()
    time.sleep(0.5)   # the first run waits for a reader of the FIFO
    gemo_cli._publish([("output", shared, "second")], set(), [], False, None)
    t.join()
    assert failed
    assert open(shared).read() == "second"
    assert not [n for n in os.listdir(str(tmp_path)) if n.startswith(".gemo-")]


@posix_only
def test_new_output_created_meanwhile_is_not_replaced(tmp_path, monkeypatch):
    # io#6: a destination created by another program after the run found it missing
    target = str(tmp_path / "r.owl")
    real = gemo_cli._write_all

    def other_program_creates(fd, data, regular, deadline):
        write(target, "other program")
        return real(fd, data, regular, deadline)

    monkeypatch.setattr(gemo_cli, "_write_all", other_program_creates)
    with pytest.raises(gemo_cli._Refused):
        gemo_cli._publish([("output", target, "result")], set(), [], False, None)
    assert open(target).read() == "other program"
    assert not [n for n in os.listdir(str(tmp_path)) if n.startswith(".gemo-")]


@posix_only
def test_discarded_output_leaves_no_identity_behind(tmp_path):
    # io#20: the identity of a new output removed after a failure stayed in written, and a new
    # summary file that reused its inode was refused
    fifo = str(tmp_path / "gate.fifo")
    os.mkfifo(fifo)
    written = []
    with pytest.raises(gemo_cli._WriteTimeout):
        gemo_cli._publish([("output", str(tmp_path / "new.owl"), "x"), ("--general-module", fifo, "y")],
                          set(), [], False, time.monotonic() + 0.5, written)
    assert written == [] and not (tmp_path / "new.owl").exists()


@posix_only
def test_failed_write_through_a_dangling_symbolic_link(tmp_path):
    # io#18: O_CREAT through a dangling link created its target, which was not removed after a
    # failure (created=False)
    if not os.path.exists("/dev/full"):
        pytest.skip("no /dev/full")
    write(tmp_path / "o.owl", F)
    write(tmp_path / "s.sig", F_SIG)
    os.symlink("actual-dm.owl", str(tmp_path / "dm-link.owl"))
    p = cli(["o.owl", "s.sig", "-o", "/dev/full", "--deductive-module", "dm-link.owl"], tmp_path)
    assert p.returncode == 1
    assert not os.path.lexists(str(tmp_path / "actual-dm.owl")) and os.path.islink(str(tmp_path / "dm-link.owl"))
    # a successful run writes the file that the link names
    p = cli(["o.owl", "s.sig", "-o", "dm-link.owl"], tmp_path)
    assert p.returncode == 0 and os.path.islink(str(tmp_path / "dm-link.owl"))
    assert "SubClassOf" in (tmp_path / "actual-dm.owl").read_text()


# ---------------------------------------------------------------- input documents

def test_file_without_identity_makes_the_documents_incomplete_except_the_root(tmp_path):
    # io#3: on Windows (no unix file attributes) an imported file read without an identity
    # counted as protected; only the root document, identified before it was read, may lack one
    d = tmp_path / "snapshot"
    d.mkdir()
    root, child = str(tmp_path / "root.owl"), str(tmp_path / "child.owl")
    write(d / "documents.txt", f"F\t{root.encode().hex()}\nE\t1\n")
    assert gemo_api.read_documents(str(tmp_path), root)[1] is True
    assert gemo_api.read_documents(str(tmp_path))[1] is False
    write(d / "documents.txt", f"F\t{root.encode().hex()}\nF\t{child.encode().hex()}\nE\t2\n")
    assert gemo_api.read_documents(str(tmp_path), root)[1] is False
    write(d / "documents.txt", f"F\t{root.encode().hex()}\nF\t{child.encode().hex()}\t1\t2\nE\t2\n")
    assert gemo_api.read_documents(str(tmp_path), root)[1] is True


@posix_only
def test_signature_replaced_by_a_fifo_is_refused_at_once(tmp_path):
    # io#21: the capture of the signature opened it blocking: a FIFO without a writer put in
    # its place after the check blocked the run forever
    sig = write(tmp_path / "s.sig", F_SIG)
    st = os.stat(sig)
    os.unlink(sig)
    os.mkfifo(sig)
    errors = []

    def capture():
        try:
            gemo_api._capture(sig, (st.st_dev, st.st_ino), str(tmp_path), "copy.sig")
        except Exception as e:
            errors.append(e)

    t = threading.Thread(target=capture, daemon=True)
    t.start()
    t.join(20)
    assert not t.is_alive(), "the capture blocked on the FIFO"
    assert errors and "replaced" in str(errors[0])


# ---------------------------------------------------------------- oracle

@pytest.fixture(scope="module")
def oracle_classes(tmp_path_factory):
    if not shutil.which("javac"):
        pytest.skip("javac not available")
    out = str(tmp_path_factory.mktemp("oracle"))
    subprocess.run(["javac", "-nowarn", "-cp", CLAUSES_JAR, "-d", out, os.path.join(HERE, "oracle", "GeMoOracle.java")],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return out


def run_oracle(classes, ont, res, sig):
    cmd = ["java", "-cp", CLAUSES_JAR + os.pathsep + classes, "GeMoOracle", str(ont), str(res), str(sig), "--subset"]
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=300, check=True)
    r = json.loads([line for line in p.stdout.split(b"\n") if line.startswith(b"{")][-1])
    return r["not_in_O"], r["not_in_O_all_axioms"], r["subset_search_incomplete"]


def test_oracle_marker_of_normalised_times_cannot_be_forged(oracle_classes, tmp_path):
    # io#7: a generated annotation whose time was replaced by the oracle's marker text
    # "<time of parsing>" was not a time, stayed as it was, and equalled the normalised original
    o = write(tmp_path / "o.owl", "Ontology(\n DisjointClasses(<urn:A> <urn:A>)\n SubClassOf(<urn:B> <urn:A>)\n)\n")
    sig = write(tmp_path / "s.sig", F_SIG)
    result = gemo_api.compute_general_module(o, sig, timeout=300)
    assert result.status == "ok"
    dm = result.deductive_module
    import re
    stamp = re.search(r'https://github.com/owlcs/owlapi/ on ([^"]*)"', dm).group(1)
    assert run_oracle(oracle_classes, o, write(tmp_path / "dm.owl", dm), sig) == (0, 0, False)
    for marker in ("<time of parsing>", "<time of parsing 1>"):
        forged = write(tmp_path / "forged.owl", dm.replace(stamp, marker))
        assert run_oracle(oracle_classes, o, forged, sig) == (1, 1, False), marker


def test_oracle_distinguished_blank_node_without_factorial_search(oracle_classes, tmp_path):
    # io#12: one blank node distinguished by its annotation, in two axioms of the result that
    # can only go to different blank nodes of O; its ten companions were permuted (10!) until
    # the node limit (INCONCLUSIVE)
    def k(j, x):
        return " ".join([f"Annotation(<urn:p> _:{x}{j})"] + [f"Annotation(<urn:q> _:{x}{i})" for i in range(11) if i != j])
    o = write(tmp_path / "o.owl", f"Ontology(\n SubClassOf({k(0, 'x')} <urn:A> <urn:B>)\n"
                                  f" SubClassOf({k(1, 'x')} <urn:B> <urn:C>)\n)\n")
    dm = write(tmp_path / "dm.owl", f"Ontology(\n SubClassOf({k(0, 'u')} <urn:A> <urn:B>)\n"
                                    f" SubClassOf({k(0, 'u')} <urn:B> <urn:C>)\n)\n")
    sig = write(tmp_path / "s.sig", "urn:A urn:B urn:C\n\n")
    assert run_oracle(oracle_classes, o, dm, sig) == (1, 1, False)
    assert run_oracle(oracle_classes, o, o, sig) == (0, 0, False)
