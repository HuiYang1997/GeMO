"""Regression tests for the input/output defects of the seventh audit round (group io).

Run with:  python -m pytest tests   (needs Java on the PATH)
"""
import os
import shutil
import signal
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


def driver(code, args, cwd, **kw):
    """Run the Python code (sys.argv[1:]: args) in a subprocess."""
    kw.setdefault("stdout", subprocess.PIPE)
    kw.setdefault("stderr", subprocess.PIPE)
    kw.setdefault("timeout", 300)
    return subprocess.run([sys.executable, "-c", code] + list(args), cwd=str(cwd), env=env(), **kw)


def importing(tmp_path):
    """root.owl importing child.owl (F), and the signature s.sig."""
    child = write(tmp_path / "child.owl", F)
    root = write(tmp_path / "root.owl", "Ontology(\n Import(<" + "file://" + ("" if child.startswith("/") else "/")
                 + child.replace(os.sep, "/") + ">)\n)\n")
    sig = write(tmp_path / "s.sig", F_SIG)
    return root, child, sig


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


def private_files(directory):
    return [n for n in os.listdir(str(directory)) if n.startswith(".gemo-")]


# ---------------------------------------------------------------- publishing the results

CREATED_DURING_THE_RUN = """
import sys
import gemo.cli as cli
real = cli.compute_general_module
def compute(*a, **k):   # another program creates the output file while GeMo computes
    result = real(*a, **k)
    with open(sys.argv[1], "w") as f:
        f.write("other program")
    return result
cli.compute_general_module = compute
sys.exit(cli.main(sys.argv[2:]))
"""


def test_output_created_by_another_program_during_the_run_is_kept(tmp_path):
    # io#1: a destination missing when the run started, created by another program before the
    # results were written, was opened as an existing file, truncated and overwritten
    write(tmp_path / "o.owl", F)
    write(tmp_path / "s.sig", F_SIG)
    p = driver(CREATED_DURING_THE_RUN, ["r.owl", "o.owl", "s.sig", "-o", "r.owl"], tmp_path)
    assert p.returncode == 1, p.stderr
    assert (tmp_path / "r.owl").read_text() == "other program"
    assert b"created by another program" in p.stderr
    assert not private_files(tmp_path)


@pytest.mark.skipif(not os.path.isdir("/proc/self/fd"), reason="needs /proc/self/fd")
def test_private_file_cannot_be_a_second_output(tmp_path):
    # io#2: the identity of the private file of a new output was not protected: a second
    # destination naming it (/proc/self/fd/N) wrote into it, and gm* was published holding dm
    fd = os.open(os.devnull, os.O_RDONLY)
    os.close(fd)   # the private file of r.owl gets this descriptor
    with pytest.raises((gemo_cli._Refused, OSError)):
        gemo_cli._publish([("output", str(tmp_path / "r.owl"), "gm*"),
                           ("--deductive-module", f"/proc/self/fd/{fd}", "dm")], set(), [], False, None)
    assert not (tmp_path / "r.owl").exists()
    assert not private_files(tmp_path)


@posix_only
def test_failed_later_output_publishes_no_new_file(tmp_path):
    # io#13: a new file was published before a later destination failed
    if not os.path.exists("/dev/full"):
        pytest.skip("no /dev/full")
    write(tmp_path / "o.owl", F)
    write(tmp_path / "s.sig", F_SIG)
    p = cli(["o.owl", "s.sig", "-o", "new.owl", "--general-module", "/dev/full"], tmp_path)
    assert p.returncode == 1
    assert not (tmp_path / "new.owl").exists()
    assert not private_files(tmp_path)


def test_nothing_is_published_after_the_deadline(tmp_path, monkeypatch):
    # io#14: a new file whose write ended after the deadline was still published (exit 0)
    real = gemo_cli._write_all

    def slow(fd, data, regular, deadline):
        real(fd, data, regular, deadline)
        time.sleep(0.6)

    monkeypatch.setattr(gemo_cli, "_write_all", slow)
    with pytest.raises(gemo_cli._WriteTimeout):
        gemo_cli._publish([("output", str(tmp_path / "new.owl"), "x")], set(), [], False, time.monotonic() + 0.3)
    assert not (tmp_path / "new.owl").exists()
    assert not private_files(tmp_path)


def test_replaced_private_file_is_neither_published_nor_removed(tmp_path, monkeypatch):
    # io#10: the private file's name was trusted: a file put there by another program was
    # published as the result, or removed after a failure
    real = gemo_cli._write_all

    def replace_private_file(fd, data, regular, deadline):
        real(fd, data, regular, deadline)
        name = private_files(tmp_path)[0]
        os.rename(str(tmp_path / name), str(tmp_path / "moved-away"))
        write(tmp_path / name, "other program")

    monkeypatch.setattr(gemo_cli, "_write_all", replace_private_file)
    with pytest.raises(gemo_cli._Refused):
        gemo_cli._publish([("output", str(tmp_path / "new.owl"), "result")], set(), [], False, None)
    assert not (tmp_path / "new.owl").exists()
    names = private_files(tmp_path)
    assert len(names) == 1 and (tmp_path / names[0]).read_text() == "other program"


def test_without_hard_links_a_new_file_is_never_replaced(tmp_path, monkeypatch):
    # io#11: when the hard link failed (any error), an existence check and a rename followed,
    # which replaced a file created between the two
    target = str(tmp_path / "new.owl")

    def no_link(src, dst, *a, **k):
        raise PermissionError(1, "Operation not permitted")

    real_rename, raced = os.rename, []

    def racing_rename(src, dst, *a, **k):   # another program creates the file just before
        write(dst, "other program")
        raced.append(dst)
        return real_rename(src, dst, *a, **k)

    monkeypatch.setattr(os, "link", no_link)
    monkeypatch.setattr(os, "rename", racing_rename)
    written = gemo_cli._publish([("output", target, "result")], set(), [], False, None)
    assert not raced, "a rename replaced the file of another program"
    assert open(target).read() == "result" and len(written) == 1
    assert not private_files(tmp_path)
    os.unlink(target)

    def link_after_another_program(src, dst, *a, **k):
        write(dst, "other program")
        raise PermissionError(1, "Operation not permitted")

    monkeypatch.setattr(os, "link", link_after_another_program)
    with pytest.raises(gemo_cli._Refused):
        gemo_cli._publish([("output", target, "result")], set(), [], False, None)
    assert open(target).read() == "other program"
    assert not private_files(tmp_path)


@pytest.mark.skipif(not hasattr(os, "symlink") or os.name != "posix", reason="needs symbolic links")
def test_dangling_link_through_a_missing_directory_is_refused(tmp_path):
    # io#12: os.path.realpath turned missing/../actual.owl into actual.owl, which was created
    # although the link cannot be followed
    link = str(tmp_path / "link.owl")
    os.symlink("missing/../actual.owl", link)
    with pytest.raises(OSError):
        gemo_cli._publish([("output", link, "x")], set(), [], False, None)
    assert not os.path.lexists(str(tmp_path / "actual.owl"))
    os.unlink(link)
    os.symlink("actual.owl/", link)   # a trailing slash: a directory, not a file
    with pytest.raises((gemo_cli._Refused, OSError)):
        gemo_cli._publish([("output", link, "x")], set(), [], False, None)
    assert not os.path.lexists(str(tmp_path / "actual.owl"))
    assert not private_files(tmp_path)


# ---------------------------------------------------------------- the standard error

LOGGING_HOST = """
import logging, sys
logging.basicConfig(level=logging.DEBUG)   # a hosting application's logging, set up before GeMo
from gemo.cli import main
sys.exit(main(sys.argv[1:]))
"""


@posix_only
def test_logging_of_a_host_application_does_not_reach_an_imported_document(tmp_path):
    # io#4: a handler of the root logger configured before main wrote the trace straight to
    # the standard error, an imported document, bypassing the held-back diagnostics
    root, child, sig = importing(tmp_path)
    with open(child, "ab") as stream:
        p = driver(LOGGING_HOST, ["root.owl", "s.sig", "-v", "-o", "r.owl"], tmp_path, stderr=stream)
    assert p.returncode == 1
    assert open(child, encoding="utf-8").read() == F
    # the root logger of the host is as it was, and the trace still reaches an ordinary log
    with open(tmp_path / "log.txt", "wb") as stream:
        p = driver(LOGGING_HOST, ["root.owl", "s.sig", "-v", "-o", "r2.owl"], tmp_path, stderr=stream)
    assert p.returncode == 0
    assert "gm* written" in (tmp_path / "log.txt").read_text()


def test_held_diagnostics_not_released_into_a_file_filled_meanwhile(tmp_path):
    # io#9: a standard error file empty at the start, filled by another program (an ontology)
    # during the run, got the diagnostics held back
    log = tmp_path / "err.owl"
    write(log, "")
    with open(log, "a") as stream:
        diag = gemo_cli._Diagnostics(stream)
        diag.write("gemo: a diagnostic\n")
        write(log, F)   # meanwhile another program writes the file
        diag.release()
        getattr(diag, "restore", lambda: None)()   # (round 7)
    assert log.read_text() == F
    with open(log, "w") as stream:   # still empty: the diagnostics are written
        diag = gemo_cli._Diagnostics(stream)
        diag.write("gemo: a diagnostic\n")
        diag.release()
    assert log.read_text() == "gemo: a diagnostic\n"


@posix_only
def test_full_diagnostics_queue_never_blocks(tmp_path):
    # io#15/alg#10: a diagnostic that did not fit into the 4 MiB queue waited until the
    # deadline (the time limit plus 5 s), with the results still to be written
    r, w = full_pipe()
    stream = open(w, "w", closefd=False)
    done = []

    def run():
        diag = gemo_cli._Diagnostics(stream)
        diag.deadline = time.monotonic() + 60
        diag.write("x" * (5 << 20))
        diag.write("\n")
        diag.write("next diagnostic\n")
        done.append(True)

    try:
        t = threading.Thread(target=run, daemon=True)
        t.start()
        t.join(10)
        assert done, "a diagnostic blocked"
    finally:
        os.close(r)
        os.close(w)


@posix_only
def test_usage_error_with_a_full_standard_error_ends(tmp_path):
    # io#16: a usage error was written to a full stderr pipe without any deadline: hang
    write(tmp_path / "o.owl", F)
    write(tmp_path / "s.sig", F_SIG)
    r, w = full_pipe()
    try:
        p = subprocess.Popen([sys.executable, "-m", "gemo", "o.owl", "s.sig", "--timeout", "2", "--bogus"],
                             cwd=str(tmp_path), env=env(), stdout=subprocess.DEVNULL, stderr=w)
        try:
            assert p.wait(30) == 2
        finally:
            p.kill()
            p.wait()
    finally:
        os.close(r)
        os.close(w)


@posix_only
def test_sigterm_does_not_wait_for_blocked_diagnostics(tmp_path):
    # io#17: after SIGTERM the run waited for a blocked diagnostic until the time limit (here
    # an hour)
    write(tmp_path / "o.owl", F)
    write(tmp_path / "s.sig", F_SIG)
    os.mkfifo(str(tmp_path / "gate.fifo"))
    r, w = full_pipe()
    try:
        p = subprocess.Popen([sys.executable, "-m", "gemo", "o.owl", "s.sig", "-o", "gate.fifo", "--keep-workspace",
                              "work", "--timeout", "3600"], cwd=str(tmp_path), env=env(),
                             stdout=subprocess.DEVNULL, stderr=w)
        try:
            limit = time.monotonic() + 120
            while time.monotonic() < limit and p.poll() is None and not any(
                    os.path.exists(os.path.join(str(tmp_path), "work", d, "gmStar.owl"))
                    for d in (os.listdir(str(tmp_path / "work")) if (tmp_path / "work").exists() else [])):
                time.sleep(0.2)
            time.sleep(2)   # the result is computed: the run waits for a reader of the FIFO
            assert p.poll() is None
            p.send_signal(signal.SIGTERM)
            assert p.wait(30) == 128 + signal.SIGTERM
        finally:
            p.kill()
            p.wait()
    finally:
        os.close(r)
        os.close(w)


@posix_only
def test_timed_writes_end_their_threads(tmp_path):
    # io#21/alg#13: every write with a deadline left a waiting daemon thread behind
    r, w = os.pipe()
    received = []
    try:
        before = threading.active_count()
        for _ in range(5):
            reader = threading.Thread(target=lambda: received.append(os.read(r, 100)), daemon=True)
            reader.start()
            gemo_cli._write_all(w, b"result", False, time.monotonic() + 30)
            reader.join(10)
        time.sleep(0.2)
        assert threading.active_count() == before
        assert received == [b"result"] * 5
    finally:
        os.close(r)
        os.close(w)


SILENCED_HOST = """
import os, sys
from gemo.cli import main
status = main(sys.argv[1:])
os.write(2, b"the host's own message\\n")
sys.exit(status)
"""


@posix_only
def test_silenced_standard_error_is_restored_for_an_in_process_call(tmp_path):
    # io#22: the dropped diagnostics pointed descriptor 2 to the null device for good: later
    # messages of the calling application were lost
    write(tmp_path / "o.owl", F)
    log = write(tmp_path / "log.txt", "earlier log\n")
    with open(log, "ab") as stream:
        p = driver(SILENCED_HOST, ["o.owl", "missing.sig"], tmp_path, stderr=stream)
    assert p.returncode == 1
    assert open(log).read() == "earlier log\nthe host's own message\n"


def test_timeout_too_large_for_a_float_is_a_value_error():
    # io#24: float(10**400) raised OverflowError
    with pytest.raises(ValueError):
        gemo_api.check_timeout(10 ** 400)
    assert gemo_api.check_timeout(10 ** 6) == 1e6


# ---------------------------------------------------------------- Windows behaviour (simulated)

def test_root_document_without_identity_must_still_be_at_its_path(tmp_path, monkeypatch):
    # io#3/alg#5: without the identity of the file read (Windows), the root document counted as
    # protected by its path alone, also if the file read was another one (replaced before it
    # was read, moved away afterwards)
    o = write(tmp_path / "o.owl", F)
    sig = write(tmp_path / "s.sig", F_SIG)
    real = gemo_api.take_snapshot

    def windows(*a, **k):
        snapshot = real(*a, **k)
        snapshot.root = None   # no identity from Java
        os.rename(o, str(tmp_path / "moved.owl"))   # the file read was moved away
        write(o, F)
        return snapshot

    monkeypatch.setattr(gemo_api, "take_snapshot", windows)
    result = gemo_api.compute_general_module(o, sig, timeout=300)
    assert result.status == "error" and "replaced" in result.message
    assert not result.input_documents_complete   # (an existing file is not overwritten, e.g. by a summary)

    def unchanged(*a, **k):
        snapshot = real(*a, **k)
        snapshot.root = None
        return snapshot

    monkeypatch.setattr(gemo_api, "take_snapshot", unchanged)
    result = gemo_api.compute_general_module(o, sig, timeout=300)   # the file read is still there
    assert result.status == "ok" and result.input_documents_complete


def test_pipes_without_identity_are_different_destinations():
    # io#18: on Windows pipes have st_ino 0: two different pipes were one destination
    import stat
    fifo = os.stat_result((stat.S_IFIFO | 0o600, 0, 0, 1, 0, 0, 0, 0, 0, 0))
    assert gemo_cli._key(fifo)[0] != gemo_cli._key(fifo)[0]
    regular = os.stat_result((stat.S_IFREG | 0o600, 0, 0, 1, 0, 0, 0, 0, 0, 0))
    assert gemo_cli._key(regular)[0] == gemo_cli._key(regular)[0]   # (never taken for another file)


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
    import json
    cmd = ["java", "-cp", CLAUSES_JAR + os.pathsep + classes, "GeMoOracle", str(ont), str(res), str(sig), "--subset"]
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=300, check=True)
    r = json.loads([line for line in p.stdout.split(b"\n") if line.startswith(b"{")][-1])
    return r["not_in_O"], r["not_in_O_all_axioms"], r["subset_search_incomplete"]


def test_oracle_context_multisets_of_the_current_candidate(oracle_classes, tmp_path):
    # io#20/alg#12: the context multisets were compared only for later axioms, and only once a
    # complete renaming was known: one axiom whose individuals have other context multiplicities
    # (10 p and 11 q against 11 p and 10 q) was permuted until the node limit (INCONCLUSIVE)
    def axiom(x, p, q):
        notes = [f"Annotation(<urn:p> _:{x}p{i})" for i in range(p)] + \
                [f"Annotation(<urn:q> _:{x}q{i})" for i in range(q)]
        return f" SubClassOf({' '.join(notes)} <urn:A> <urn:B>)\n"
    o = write(tmp_path / "o.owl", "Ontology(\n" + axiom("o", 10, 11) + ")\n")
    dm = write(tmp_path / "dm.owl", "Ontology(\n" + axiom("d", 11, 10) + ")\n")
    sig = write(tmp_path / "s.sig", F_SIG)
    start = time.monotonic()
    assert run_oracle(oracle_classes, o, dm, sig) == (1, 1, False)
    assert time.monotonic() - start < 60
    same = write(tmp_path / "same.owl", "Ontology(\n" + axiom("d", 10, 11) + ")\n")
    assert run_oracle(oracle_classes, o, same, sig) == (0, 0, False)
