"""Regression tests for the input/output defects of the second audit round (group io).

Run with:  python -m pytest tests   (needs Java on the PATH)
"""
import json
import os
import re
import signal
import subprocess
import sys
import time

import pytest

from gemo import compute_general_module
from gemo import deductive
from gemo.hypergraph_ont import LazyCD

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
OWL = "Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n"


def write(path, text):
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    return str(path)


def logical(text):
    """The logical axiom lines (SubClassOf ...) of a functional-syntax document."""
    # split at \n only: IRIs may contain U+2028 etc., which str.splitlines() treats as line breaks
    return sorted(l for l in text.split("\n") if l.startswith(("SubClassOf(", "EquivalentClasses(")))


def gemo(tmp_path, ontology, signature, **kw):
    o = write(tmp_path / "o.owl", ontology)
    s = write(tmp_path / "s.sig", signature)
    kw.setdefault("timeout", 300)
    result = compute_general_module(o, s, **kw)
    assert result.status == "ok", result.message
    return result


def cli(args, cwd, **kw):
    env = dict(os.environ, PYTHONPATH=ROOT + os.pathsep + os.environ.get("PYTHONPATH", ""))
    env.update(kw.pop("env", {}))
    return subprocess.run([sys.executable, "-m", "gemo"] + args, cwd=str(cwd), env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300, **kw)


# io#1: the path is resolved through the file system once (symbolic link, then ..)
def test_symlink_then_dotdot_reads_the_file_that_was_checked(tmp_path):
    (tmp_path / "x" / "sub").mkdir(parents=True)
    (tmp_path / "w").mkdir()
    os.symlink(str(tmp_path / "x" / "sub"), str(tmp_path / "w" / "via"))
    write(tmp_path / "x" / "o.owl", "Ontology(\n SubClassOf(<urn:A> <urn:B>)\n)\n")
    write(tmp_path / "w" / "o.owl", "Ontology(\n SubClassOf(<urn:B> <urn:A>)\n)\n")
    write(tmp_path / "w" / "s.sig", "urn:A urn:B\n\n")
    cwd = os.getcwd()
    os.chdir(str(tmp_path / "w"))
    try:
        result = compute_general_module(os.path.join("via", "..", "o.owl"), "s.sig", deductive_module=False)
    finally:
        os.chdir(cwd)
    assert result.status == "ok", result.message
    assert logical(result.gm_star) == ["SubClassOf(<urn:A> <urn:B>)"]


# io#2: Java's and Python's recognisers of definers / role literals agree on every character
@pytest.mark.parametrize("ch", [" ", " ", "\u0085"])
def test_line_separator_in_a_class_that_looks_like_a_role_literal(tmp_path, ch):
    r = f"http://e/r{ch}x"
    result = gemo(tmp_path, f"Ontology(\n Declaration(ObjectProperty(<{r}>))\n SubClassOf(<urn:A> <E{r}._D77>)\n)\n",
                  f"urn:A E{r}._D77\n{r}\n")
    assert logical(result.gm_star) == [f"SubClassOf(<urn:A> <E{r}._D77>)"]
    assert logical(result.deductive_module) == [f"SubClassOf(<urn:A> <E{r}._D77>)"]


def test_class_name_with_comma_space_is_not_split(tmp_path):
    # the clause format separates literals by ", "
    result = gemo(tmp_path, "Ontology(\n Declaration(Class(<urn:B>))\n Declaration(ObjectProperty(<urn:r>))\n"
                            " SubClassOf(<urn:A> <urn:B, +Eurn:r._D5>)\n)\n", "urn:A urn:B\nurn:r\n")
    assert logical(result.gm_star) == []


def test_role_name_with_comma_space_round_trips(tmp_path):
    result = gemo(tmp_path, "Ontology(\n SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:x, -urn:A> <urn:B>))\n"
                            " SubClassOf(<urn:B> <urn:C>)\n)\n", "urn:A urn:C\n\n")
    assert logical(result.gm_star) == []
    result = gemo(tmp_path, "Ontology(\n SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:x, -urn:A> <urn:B>))\n"
                            " SubClassOf(<urn:B> owl:Nothing)\n)\n", "urn:A\n\n")
    assert logical(result.gm_star) == ["SubClassOf(<urn:A> owl:Nothing)"]
    assert "<urn:x, -urn:A>" in result.deductive_module


# io#3: tagged keys: the class <owl:Nothing> is not owl:Nothing
def test_class_named_owl_nothing_is_not_bottom(tmp_path):
    result = gemo(tmp_path, OWL + "Ontology(\n SubClassOf(<urn:A> <owl:Nothing>)\n SubClassOf(<urn:A> owl:Nothing)\n"
                                  " SubClassOf(<urn:B> <urn:A>)\n)\n", "urn:B <owl:Nothing>\n\n")
    assert logical(result.gm_star) == ["SubClassOf(<urn:B> owl:Nothing)"]
    assert logical(result.deductive_module) == ["SubClassOf(<urn:A> owl:Nothing)", "SubClassOf(<urn:B> <urn:A>)"]


def test_classes_named_owl_thing_and_owl_nothing(tmp_path):
    result = gemo(tmp_path, OWL + "Ontology(\n SubClassOf(owl:Thing <owl:Nothing>)\n SubClassOf(<owl:Thing> owl:Nothing)\n)\n",
                  "<owl:Thing> <owl:Nothing>\n\n")
    assert len(logical(result.deductive_module)) == 2


# io#4, io#11: no global intern table; definer keys are computed without recursion
def test_definer_keys_are_iterative_and_per_call():
    assert not hasattr(deductive, "_INTERN")
    table = LazyCD()
    n = 20000
    table.define(f"D{n}", [("<urn:B>",)])
    for i in range(n - 1, 0, -1):
        table.define(f"D{i}", [(("some", "urn:r", f"D{i + 1}"),)])
    memo, intern = {}, {}
    deductive._definer_keys(table, ["D1"], memo, intern)
    assert len(memo) == n and len(intern) == n
    # equal structures get equal keys, within one intern table
    memo2 = {}
    deductive._definer_keys(table, ["D5"], memo2, intern)
    assert memo2["D5"] == memo["D5"]


def test_nothing_traced_gives_empty_dm_at_once():
    text, count = deductive.deductive_module_axioms(None, [], None, None)
    assert count == 0 and logical(text) == []


# io#5: one snapshot of the imports closure; input documents are reported
def test_imports_are_read_once_into_the_snapshot(tmp_path):
    imported = write(tmp_path / "imported.owl", "Ontology(<urn:imp>\n SubClassOf(Annotation(<urn:note> \"x\") <urn:A> <urn:B>)\n)\n")
    result = gemo(tmp_path, f"Ontology(<urn:root>\n Import(<file://{imported}>)\n SubClassOf(<urn:B> <urn:C>)\n)\n",
                  "urn:A urn:C\n\n")
    assert logical(result.gm_star) == ["SubClassOf(<urn:A> <urn:C>)"]
    assert logical(result.deductive_module) == sorted(['SubClassOf(Annotation(<urn:note> "x") <urn:A> <urn:B>)',
                                                       "SubClassOf(<urn:B> <urn:C>)"])
    assert os.path.realpath(imported) in result.input_documents
    assert result.stats["dm"] == {"axioms": 2}


# io#9, io#16: dm is written by the OWL API from the axioms, renamings undone structurally
def test_annotation_literal_that_looks_like_an_alias_is_kept(tmp_path):
    result = gemo(tmp_path, "Ontology(\n SubClassOf(Annotation(<urn:note> \"<urn:gemo:escaped:1>\") <Eurn:r._D1> <urn:B>)\n)\n",
                  "Eurn:r._D1 urn:B\n\n")
    assert logical(result.gm_star) == ["SubClassOf(<Eurn:r._D1> <urn:B>)"]
    assert logical(result.deductive_module) == [
        'SubClassOf(Annotation(<urn:note> "<urn:gemo:escaped:1>") <Eurn:r._D1> <urn:B>)']


def test_multiline_annotation_literal_is_kept(tmp_path):
    literal = "first\n#literal-content\n  last  "
    result = gemo(tmp_path, f"Ontology(\n SubClassOf(Annotation(<urn:note> \"{literal}\") <urn:A> <urn:B>)\n)\n",
                  "urn:A urn:B\n\n")
    assert f'"{literal}"' in result.deductive_module
    assert result.stats["dm"] == {"axioms": 1}


# io#14: signature names are resolved among the names of the ontology only
def test_internal_alias_is_not_a_signature_name(tmp_path):
    result = gemo(tmp_path, "Ontology(\n SubClassOf(<Eurn:r._D1> <urn:B>)\n)\n", "urn:gemo:escaped:1 urn:B\n\n")
    assert logical(result.gm_star) == []
    assert result.ignored_signature_names == ["urn:gemo:escaped:1"]


# io#15: line 1 = concept names, line 2 = role names, typed strictly
def test_signature_lines_are_typed(tmp_path):
    ont = "Ontology(\n Declaration(ObjectProperty(<urn:P>))\n SubClassOf(<urn:A> <urn:P>)\n)\n"
    result = gemo(tmp_path, ont, "urn:A\nurn:P\n")
    assert logical(result.gm_star) == []
    assert result.ignored_signature_names == []
    result = gemo(tmp_path, ont, "urn:A urn:P\n\n")
    assert logical(result.gm_star) == ["SubClassOf(<urn:A> <urn:P>)"]
    # a role on line 1 / a class on line 2 is ignored; further lines are classified
    result = gemo(tmp_path, "Ontology(\n SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:r> <urn:B>))\n)\n",
                  "urn:A urn:r\nurn:B\n")
    assert result.ignored_signature_names == ["urn:r", "urn:B"]
    result = gemo(tmp_path, "Ontology(\n SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:r> <urn:B>))\n)\n",
                  "urn:A\n\nurn:B urn:r\n")
    assert logical(result.gm_star) == ["SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:r> <urn:B>))"]


# io#10: hard links and documents of the imports closure are protected
def test_cli_refuses_hard_link_to_input(tmp_path):
    write(tmp_path / "o.owl", "Ontology(\n SubClassOf(<urn:A> <urn:B>)\n)\n")
    write(tmp_path / "s.sig", "urn:A urn:B\n\n")
    os.link(str(tmp_path / "o.owl"), str(tmp_path / "report.json"))
    p = cli(["o.owl", "s.sig", "-o", "gm.owl", "--summary", "report.json"], tmp_path)
    assert p.returncode == 2
    assert (tmp_path / "o.owl").read_text().startswith("Ontology(")


def test_cli_refuses_imported_document_as_output(tmp_path):
    imported = write(tmp_path / "imported.owl", "Ontology(<urn:imp>\n SubClassOf(<urn:A> <urn:B>)\n)\n")
    write(tmp_path / "root.owl", f"Ontology(<urn:root>\n Import(<file://{imported}>)\n)\n")
    write(tmp_path / "s.sig", "urn:A urn:B\n\n")
    p = cli(["root.owl", "s.sig", "-o", "gm.owl", "--summary", "imported.owl"], tmp_path)
    assert p.returncode == 1
    assert (tmp_path / "imported.owl").read_text().startswith("Ontology(<urn:imp>")
    assert not (tmp_path / "gm.owl").exists()


# io#7, io#18, io#19: one interpretation of '-', failed summary is an error, UTF-8 on stdout
def test_cli_summary_dash_is_standard_output(tmp_path):
    write(tmp_path / "-", "Ontology(\n SubClassOf(<urn:A> <urn:B>)\n)\n")
    write(tmp_path / "s.sig", "urn:A urn:B\n\n")
    p = cli(["./-", "s.sig", "-o", "gm.owl", "--summary", "-"], tmp_path)
    assert p.returncode == 0, p.stderr
    assert json.loads(p.stdout.decode("utf-8"))["status"] == "ok"
    assert (tmp_path / "-").read_text().startswith("Ontology(")
    p = cli(["./-", "s.sig", "-o", "-", "--summary", "-"], tmp_path)
    assert p.returncode == 2


def test_cli_failed_summary_exits_1(tmp_path):
    write(tmp_path / "o.owl", "Ontology(\n SubClassOf(<urn:A> <urn:B>)\n)\n")
    write(tmp_path / "s.sig", "urn:A urn:B\n\n")
    p = cli(["o.owl", "s.sig", "-o", "gm.owl", "--summary", str(tmp_path / "missing-dir" / "s.json")], tmp_path)
    assert p.returncode == 1


def test_cli_stdout_is_utf8(tmp_path):
    write(tmp_path / "o.owl", "Ontology(\n SubClassOf(<urn:A> <http://e/Café>)\n)\n")
    write(tmp_path / "s.sig", "urn:A http://e/Café\n\n")
    p = cli(["o.owl", "s.sig", "-o", "-"], tmp_path, env={"PYTHONIOENCODING": "ascii:replace"})
    assert p.returncode == 0, p.stderr
    assert "<http://e/Café>" in p.stdout.decode("utf-8")


# io#12: the deadline covers signature loading and the end of the run
def test_deadline_covers_signature_loading(tmp_path, monkeypatch):
    from gemo import pipeline
    original = pipeline.traversalH.load_signature

    def slow(self, *a, **kw):
        time.sleep(4)
        return original(self, *a, **kw)
    monkeypatch.setattr(pipeline.traversalH, "load_signature", slow)
    o = write(tmp_path / "o.owl", "Ontology(\n SubClassOf(<urn:A> <urn:B>)\n)\n")
    s = write(tmp_path / "s.sig", "urn:A urn:B\n\n")
    start = time.time()
    result = compute_general_module(o, s, timeout=3)
    assert result.status == "timeout"
    assert time.time() - start < 3.9


# io#13: SIGTERM stops the Java process of a worker thread before the workspace is removed
@pytest.mark.skipif(not os.path.isdir("/proc"), reason="needs /proc")
def test_sigterm_stops_java_children(tmp_path):
    n = 2000
    write(tmp_path / "o.owl", "Ontology(\n" + "".join(
        f" SubClassOf(<urn:A{i}> ObjectSomeValuesFrom(<urn:r> <urn:A{i + 1}>))\n" for i in range(n)) + ")\n")
    write(tmp_path / "s.sig", f"urn:A0 urn:A{n}\nurn:r\n")
    env = dict(os.environ, PYTHONPATH=ROOT + os.pathsep + os.environ.get("PYTHONPATH", ""))
    p = subprocess.Popen([sys.executable, "-m", "gemo", "o.owl", "s.sig", "-o", "gm.owl", "--deductive-module",
                          "dm.owl", "--timeout", "600"], cwd=str(tmp_path), env=env,
                         stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    def java_children():
        out = []
        for pid in os.listdir("/proc"):
            try:
                with open(f"/proc/{pid}/stat") as f:
                    ppid = int(f.read().rsplit(")", 1)[1].split()[1])
                with open(f"/proc/{pid}/cmdline", "rb") as f:
                    cmd = f.read()
            except (OSError, ValueError, IndexError):
                continue
            if ppid == p.pid and b"split-normalise" in cmd:
                out.append(int(pid))
        return out

    def alive(pid):
        try:
            with open(f"/proc/{pid}/stat") as f:
                return f.read().rsplit(")", 1)[1].split()[0] != "Z"
        except OSError:
            return False

    children = []
    try:
        deadline = time.time() + 120
        while not children and time.time() < deadline and p.poll() is None:
            time.sleep(0.05)
            children = java_children()
        if not children:
            pytest.skip("the split-normalise step finished too fast")
        p.send_signal(signal.SIGTERM)
        assert p.wait(timeout=30) == 128 + signal.SIGTERM
        time.sleep(0.5)
        assert not any(alive(c) for c in children)
    finally:
        if p.poll() is None:
            p.kill()
            p.wait()
        for c in children:
            if alive(c):
                os.kill(c, signal.SIGKILL)
