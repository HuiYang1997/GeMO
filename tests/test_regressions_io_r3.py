"""Regression tests for the input/output defects of the third audit round (group io).

Run with:  python -m pytest tests   (needs Java on the PATH)
"""
import json
import os
import re
import signal
import stat
import subprocess
import sys
import time

import pytest

from gemo import cli as gemo_cli
from gemo import compute_general_module
from gemo import hypergraph_ont

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
F = "Ontology(\n SubClassOf(<urn:A> <urn:B>)\n)\n"
F_SIG = "urn:A urn:B\n\n"


def write(path, text):
    with open(path, "w", encoding="utf-8", newline="") as f:
        f.write(text)
    return str(path)


def logical(text):
    return sorted(l for l in text.split("\n") if l.startswith(("SubClassOf(", "EquivalentClasses(", "DisjointUnion(")))


def gemo(tmp_path, ontology, signature, **kw):
    o = write(tmp_path / "o.owl", ontology)
    s = write(tmp_path / "s.sig", signature)
    kw.setdefault("timeout", 300)
    result = compute_general_module(o, s, **kw)
    assert result.status == "ok", result.message
    return result


def env():
    return dict(os.environ, PYTHONPATH=ROOT + os.pathsep + os.environ.get("PYTHONPATH", ""))


def cli(args, cwd, **kw):
    kw.setdefault("stdout", subprocess.PIPE)
    return subprocess.run([sys.executable, "-m", "gemo"] + args, cwd=str(cwd), env=env(),
                          stderr=subprocess.PIPE, timeout=300, **kw)


# 1: <owl:Thing> is an IRI like any other; only the built-in IRI (and the shorthand owl:Thing if
# the ontology has no such name) is the constant
def test_role_named_owl_thing_on_a_further_line(tmp_path):
    ont = "Ontology(\n SubClassOf(<urn:A> ObjectSomeValuesFrom(<owl:Thing> <urn:B>))\n)\n"
    for sig in ("urn:A urn:B\n\n<owl:Thing>\n", "urn:A urn:B\n\nowl:Thing\n", "urn:A urn:B\n<owl:Thing>\n"):
        result = gemo(tmp_path, ont, sig)
        assert logical(result.gm_star) == ["SubClassOf(<urn:A> ObjectSomeValuesFrom(<owl:Thing> <urn:B>))"], sig
        assert result.ignored_signature_names == []
    result = gemo(tmp_path, F, "urn:A urn:B owl:Thing owl:Nothing http://www.w3.org/2002/07/owl#Thing\n\n")
    assert result.ignored_signature_names == []


# 2: an early failure does not overwrite an existing file (it may be an imported document)
def test_early_failure_does_not_overwrite_an_existing_summary(tmp_path):
    child = write(tmp_path / "child.owl", "Ontology(<urn:child>\n SubClassOf(<urn:A> <urn:B>)\n)\n")
    write(tmp_path / "root.owl", f"Ontology(<urn:root>\n Import(<file://{child}>)\n)\n")
    write(tmp_path / "s.sig", F_SIG)
    p = cli(["root.owl", "missing.sig", "--summary", "child.owl"], tmp_path)
    assert p.returncode == 1
    p = cli(["root.owl", "s.sig", "--timeout", "1e-9", "--summary", "child.owl"], tmp_path)
    assert p.returncode == 1
    assert b"not overwritten" in p.stderr
    assert (tmp_path / "child.owl").read_text().startswith("Ontology(<urn:child>")
    # a new file or the standard output is fine
    p = cli(["root.owl", "missing.sig", "--summary", "new.json"], tmp_path)
    assert p.returncode == 1
    assert json.loads((tmp_path / "new.json").read_text())["status"] == "error"
    p = cli(["root.owl", "s.sig", "--timeout", "1e-9", "--summary", "-"], tmp_path)
    assert p.returncode == 3
    assert json.loads(p.stdout.decode())["status"] == "timeout"


# 3: an import through file://localhost/... is a document of the input
def test_file_localhost_import_is_protected(tmp_path):
    child = write(tmp_path / "child.owl", "Ontology(<urn:child>\n SubClassOf(<urn:A> <urn:B>)\n)\n")
    write(tmp_path / "root.owl", f"Ontology(<urn:root>\n Import(<file://localhost{child}>)\n)\n")
    write(tmp_path / "s.sig", F_SIG)
    p = cli(["root.owl", "s.sig", "-o", "gm.owl", "--summary", "child.owl"], tmp_path)
    assert p.returncode == 1
    assert (tmp_path / "child.owl").read_text().startswith("Ontology(<urn:child>")
    result = compute_general_module(str(tmp_path / "root.owl"), str(tmp_path / "s.sig"), timeout=300)
    assert os.path.realpath(child) in result.input_documents and result.input_documents_complete


# 4: the standard output is checked like a file
def test_stdout_redirected_to_an_input_is_refused(tmp_path):
    write(tmp_path / "o.owl", F)
    write(tmp_path / "s.sig", F_SIG)
    with open(tmp_path / "o.owl", "ab") as out:
        p = cli(["o.owl", "s.sig", "-o", "-"], tmp_path, stdout=out)
    assert p.returncode == 2
    assert (tmp_path / "o.owl").read_text() == F
    if os.path.exists("/dev/stdout"):
        p = cli(["o.owl", "s.sig", "-o", "-", "--summary", "/dev/stdout"], tmp_path)
        assert p.returncode == 2


# 5: the opened destination is checked (a destination replaced after the checks of main)
@pytest.mark.skipif(not hasattr(os, "symlink"), reason="needs symbolic links")
def test_destination_replaced_by_a_link_to_an_input_is_refused(tmp_path):
    o = write(tmp_path / "o.owl", F)
    os.symlink(o, str(tmp_path / "second.owl"))
    with pytest.raises(gemo_cli._Refused):
        gemo_cli._publish([("output", str(tmp_path / "first.owl"), "x"),
                           ("--general-module", str(tmp_path / "second.owl"), "y")], (), [o], False, None)
    assert (tmp_path / "o.owl").read_text() == F
    assert not (tmp_path / "first.owl").exists()   # created for this call, removed again


# 6-9: dm consists of the axioms of O exactly: shared anonymous individuals, line breaks in
# literals, one-operand constructs, IRIs that a prefix cannot abbreviate; no declarations of its own
def test_deductive_module_is_exact(tmp_path):
    ont = ("Ontology(\n"
           " Declaration(Annotation(<urn:label> \"a\") Class(<urn:A>))\n"
           " Declaration(Class(<urn:Unused>))\n"
           " SubClassOf(Annotation(<urn:source> _:s) <urn:A> <urn:X>)\n"
           " SubClassOf(Annotation(<urn:source> _:s) <urn:X> <urn:C>)\n"
           " SubClassOf(<urn:C> ObjectIntersectionOf(<urn:D> <urn:D>))\n"
           " SubClassOf(Annotation(<urn:note> \"cr\rcrlf\r\nlf\n\") <urn:D> <http://www.w3.org/2002/07/owl#a.>)\n"
           " DisjointUnion(<http://www.w3.org/2002/07/owl#a.> <urn:E> <urn:E>)\n"
           ")\n")
    result = gemo(tmp_path, ont, "urn:A urn:E\n\n", deductive_module=True)
    dm = result.deductive_module
    assert "cr\rcrlf\r\nlf\n\"" in dm
    ids = re.findall(r"Annotation\(<urn:source> (_:[^)]+)\)", dm)
    assert len(ids) == 2 and ids[0] == ids[1]
    assert "SubClassOf(<urn:C> ObjectIntersectionOf(<urn:D> <urn:D>))" in dm
    assert "DisjointUnion(<http://www.w3.org/2002/07/owl#a.> <urn:E> <urn:E>)" in dm
    assert [l for l in dm.split("\n") if l.startswith("Declaration(")] == \
        ["Declaration(Annotation(<urn:label> \"a\") Class(<urn:A>))"]
    assert result.stats["dm"]["axioms"] == 5


# found by the --hard suite after round 3: renaming a name the clause format cannot represent
# (here _D0) copied the renamed axiom with new anonymous individuals, splitting an individual
# shared with an unrenamed axiom and a declaration
def test_blank_node_shared_with_a_renamed_axiom_stays_shared(tmp_path):
    ont = ("Ontology(\n"
           " Declaration(Annotation(<urn:source> _:b0) Class(<urn:B>))\n"
           " SubClassOf(Annotation(<urn:source> _:b0) <urn:A> <_D0>)\n"
           " SubClassOf(Annotation(<urn:source> _:b0) <_D0> <urn:B>)\n"
           ")\n")
    result = gemo(tmp_path, ont, "urn:A urn:B\n\n", deductive_module=True)
    dm = result.deductive_module
    ids = re.findall(r"Annotation\(<urn:source> (_:[^)]+)\)", dm)
    assert len(ids) == 3 and len(set(ids)) == 1, dm
    assert "<_D0>" in dm


# 11: a SIGTERM between the creation of a child process and its registration
@pytest.mark.skipif(not hasattr(signal, "SIGTERM") or os.name != "posix", reason="needs POSIX signals")
def test_sigterm_during_launch_still_stops_the_child(tmp_path, monkeypatch):
    script = tmp_path / "fake-java"
    script.write_text("#!/bin/sh\nexec sleep 60\n")
    script.chmod(script.stat().st_mode | stat.S_IEXEC)
    monkeypatch.setattr(hypergraph_ont, "JAVA", str(script))
    created = []
    real = hypergraph_ont._popen

    def popen_then_sigterm(command):
        proc = real(command)
        created.append(proc)
        os.kill(os.getpid(), signal.SIGTERM)   # the handler runs at the next bytecode
        return proc

    monkeypatch.setattr(hypergraph_ont, "_popen", popen_then_sigterm)
    previous = signal.signal(signal.SIGTERM, hypergraph_ont.sigterm_exit)
    group = hypergraph_ont.ChildProcesses()
    old = hypergraph_ont.ChildProcesses.set_current(group)
    try:
        with pytest.raises(SystemExit) as e:
            try:
                hypergraph_ont.run_java(["x"])
            finally:
                group.terminate()
        assert e.value.code == 128 + signal.SIGTERM
        # stopped (and reaped) by the clean-up
        assert created and created[0].poll() is not None
    finally:
        hypergraph_ont.ChildProcesses.set_current(old)
        signal.signal(signal.SIGTERM, previous)
        for p in created:
            if p.poll() is None:
                p.kill()
                p.wait()


# 13: empty destinations are usage errors
def test_empty_destination_is_a_usage_error(tmp_path):
    write(tmp_path / "o.owl", F)
    write(tmp_path / "s.sig", F_SIG)
    for option in ("-o", "--summary", "--deductive-module", "--general-module", "--keep-workspace"):
        p = cli(["o.owl", "s.sig", option, ""], tmp_path)
        assert p.returncode == 2, option


# 14: a failed write to the standard output gives exit code 1, not 120
@pytest.mark.skipif(not os.path.exists("/dev/full"), reason="needs /dev/full")
def test_failed_stdout_exits_1(tmp_path):
    write(tmp_path / "o.owl", F)
    write(tmp_path / "s.sig", F_SIG)
    with open("/dev/full", "wb") as full:
        p = cli(["o.owl", "s.sig", "-o", "gm.owl", "--summary", "-"], tmp_path, stdout=full)
        assert p.returncode == 1
        p = cli(["o.owl", "s.sig", "-o", "-"], tmp_path, stdout=full)
        assert p.returncode == 1


# 10: --timeout covers writing the results (a named pipe without a reader)
@pytest.mark.skipif(not hasattr(os, "mkfifo"), reason="needs named pipes")
def test_timeout_covers_writing(tmp_path):
    write(tmp_path / "o.owl", F)
    write(tmp_path / "s.sig", F_SIG)
    os.mkfifo(str(tmp_path / "pipe"))
    start = time.time()
    p = cli(["o.owl", "s.sig", "-o", "pipe", "--timeout", "8", "--summary", "status.json"], tmp_path)
    assert p.returncode == 3
    assert time.time() - start < 20
    assert json.loads((tmp_path / "status.json").read_text())["status"] == "timeout"


# 12: a non-blocking standard output that is full is written completely
@pytest.mark.skipif(os.name != "posix", reason="needs fcntl")
def test_nonblocking_full_stdout_gets_everything(tmp_path):
    import fcntl
    write(tmp_path / "o.owl", F)
    write(tmp_path / "s.sig", F_SIG)
    r, w = os.pipe()
    fcntl.fcntl(w, fcntl.F_SETFL, fcntl.fcntl(w, fcntl.F_GETFL) | os.O_NONBLOCK)
    filled = 0
    try:
        while True:
            filled += os.write(w, b"x" * 4096)
    except BlockingIOError:
        pass
    p = subprocess.Popen([sys.executable, "-u", "-m", "gemo", "o.owl", "s.sig", "-o", "-"], cwd=str(tmp_path),
                         env=env(), stdout=w, stderr=subprocess.DEVNULL)
    os.close(w)
    time.sleep(1)
    data = b""
    while True:
        chunk = os.read(r, 65536)
        if not chunk:
            break
        data += chunk
    os.close(r)
    assert p.wait(timeout=300) == 0
    assert data[filled:].decode().rstrip().endswith("SubClassOf(<urn:A> <urn:B>)\n)")


# 15: the fresh alias prefix is found with one scan
def test_alias_prefix_avoids_all_occupied_prefixes(tmp_path):
    note = " ".join(["urn:gemo:escaped:"] + [f"urn:gemo:escaped-{k}:" for k in range(2, 2000)])
    result = gemo(tmp_path, f"Ontology(\n SubClassOf(Annotation(<urn:note> \"{note}\") <Eurn:r._D1> <urn:B>)\n)\n",
                  "Eurn:r._D1 urn:B\n\n", deductive_module=True)
    assert logical(result.gm_star) == ["SubClassOf(<Eurn:r._D1> <urn:B>)"]
    assert note in result.deductive_module
