"""Regression tests for the second audit round: Horn proof tracing, the test oracle and the
regression suite (group "tests")."""
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tracemalloc

import pytest

from gemo import compute_general_module
from gemo.horn_encoding import horn_encoding

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
JAR = os.path.join(ROOT, "gemo", "jars", "Ont2clauses.jar")


# ---------------------------------------------------------------- Horn proof tracing

def test_horn_trace_of_a_growing_chain_is_linear():
    # x_i is derived from x_{i-1} and the answer literal a_i: the support of x_i has i+1
    # literals, so materialising one support set per atom needs Theta(n^2) memory
    # (n = 3000: 216 MB with one set per atom, 1 MB with one justification per atom)
    n = 3000
    h = horn_encoding()
    for i in range(n + 1):
        h.add_iniitial(f"a{i}")
    h.add_inferences(["a0"], "x0")
    for i in range(1, n + 1):
        h.add_inferences([f"x{i - 1}", f"a{i}"], f"x{i}")
    h.add_inferences([f"x{n}"], "Final")
    tracemalloc.start()
    try:
        assert h.search_all("Final") == {f"a{i}" for i in range(n + 1)}
        peak = tracemalloc.get_traced_memory()[1]
    finally:
        tracemalloc.stop()
    assert peak < 20e6


def test_horn_trace_prefers_smaller_proofs_and_skips_underivable_premises():
    h = horn_encoding()
    for a in "abcde":
        h.add_iniitial(a)
    h.add_inferences(["a", "b", "c"], "x")
    h.add_inferences(["d"], "x")             # smaller proof of x
    h.clauses["z"] = {frozenset(["z"])}     # recorded, but only cyclically: never derived
    h.add_inferences(["x", "z"], "y")
    h.add_inferences(["x", "e"], "y")
    h.add_inferences(["y"], "y")             # cyclic inference
    h.add_inferences(["y", "x"], "Final")
    assert h.search("x") == {"d"}
    assert h.search_all("Final") == {"d", "e"}
    # search_all: union over all grounded inferences of the node
    h.add_inferences(["a"], "Final")
    h.clean()
    assert h.search_all("Final") == {"a", "d", "e"}


def test_no_proof_tracing_without_deductive_module(monkeypatch):
    import gemo.pipeline as pipeline

    def fail(self):
        raise AssertionError("mapback2sub_ont called although dm was not requested")
    monkeypatch.setattr(pipeline.traversalH, "mapback2sub_ont", fail)
    ont = os.path.join(ROOT, "examples", "paper_example1.owl")
    sig = os.path.join(ROOT, "examples", "paper_example1.sig")
    result = compute_general_module(ont, sig, deductive_module=False, timeout=300)
    assert result.status == "ok", result.message
    assert result.deductive_module is None and result.gm_star


# ---------------------------------------------------------------- oracle

@pytest.fixture(scope="module")
def oracle_classes(tmp_path_factory):
    if not shutil.which("javac"):
        pytest.skip("javac not available")
    out = str(tmp_path_factory.mktemp("oracle"))
    subprocess.run(["javac", "-nowarn", "-cp", JAR, "-d", out, os.path.join(HERE, "oracle", "GeMoOracle.java")],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return out


def run_oracle(classes, ont, res, sig, subset=False, timeout=120):
    cmd = ["java", "-cp", JAR + os.pathsep + classes, "GeMoOracle", str(ont), str(res), str(sig)]
    p = subprocess.run(cmd + (["--subset"] if subset else []), stdout=subprocess.PIPE,
                       stderr=subprocess.DEVNULL, timeout=timeout, check=True)
    return json.loads([line for line in p.stdout.decode().splitlines() if line.startswith("{")][-1])


def write(path, text):
    path.write_text(text, encoding="utf-8")
    return path


def test_oracle_subset_check_is_annotation_sensitive(oracle_classes, tmp_path):
    ont = write(tmp_path / "o.owl", 'Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\nOntology(\n'
                'Declaration(Class(<urn:A>)) Declaration(Class(<urn:B>)) Declaration(Class(<urn:C>))\n'
                'SubClassOf(Annotation(rdfs:comment "original") <urn:A> <urn:B>)\n)\n')
    sig = write(tmp_path / "o.sig", "urn:A urn:B\n\n")
    exact = write(tmp_path / "exact.owl", 'Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\nOntology(\n'
                  'SubClassOf(Annotation(rdfs:comment "original") <urn:A> <urn:B>)\n)\n')
    plain = write(tmp_path / "plain.owl", "Ontology(\nSubClassOf(<urn:A> <urn:B>)\n)\n")
    other = write(tmp_path / "other.owl", "Ontology(\nSubClassOf(<urn:A> <urn:B>)\n"
                  "SubClassOf(<urn:A> ObjectUnionOf(<urn:B> <urn:C>))\n)\n")
    r = run_oracle(oracle_classes, ont, exact, sig, subset=True)
    assert (r["not_in_O"], r["not_in_O_ignoring_annotations"]) == (0, 0)
    r = run_oracle(oracle_classes, ont, plain, sig, subset=True)
    assert (r["not_in_O"], r["not_in_O_ignoring_annotations"]) == (1, 0)
    r = run_oracle(oracle_classes, ont, other, sig, subset=True)
    assert (r["not_in_O"], r["not_in_O_ignoring_annotations"]) == (2, 1)


def test_oracle_subset_check_uses_both_imports_closures(oracle_classes, tmp_path):
    child = write(tmp_path / "child.owl", "Ontology(<urn:child>\nDeclaration(Class(<urn:A>)) "
                  "Declaration(Class(<urn:B>))\nSubClassOf(<urn:A> <urn:B>)\n)\n")
    root = write(tmp_path / "root.owl", f"Ontology(<urn:root>\nImport(<{child.as_uri()}>)\n)\n")
    sig = write(tmp_path / "o.sig", "urn:A urn:B\n\n")
    dm = write(tmp_path / "dm.owl", "Ontology(\nSubClassOf(<urn:A> <urn:B>)\n)\n")
    r = run_oracle(oracle_classes, root, dm, sig, subset=True)
    assert (r["not_in_O"], r["unsound"], r["sampled_missing"]) == (0, 0, 0)
    # a result that imports its axioms: they are part of the result
    bad_child = write(tmp_path / "bad_child.owl", "Ontology(<urn:bad>\nSubClassOf(<urn:B> <urn:A>)\n)\n")
    res = write(tmp_path / "res.owl", f"Ontology(\nImport(<{bad_child.as_uri()}>)\n)\n")
    r = run_oracle(oracle_classes, root, res, sig, subset=True)
    assert (r["not_in_O"], r["unsound"], r["result_size"]) == (1, 1, 1)


def test_oracle_sampling_is_bounded_for_large_signatures(oracle_classes, tmp_path):
    # 2000 classes and one role: the full candidate pool has ~32 million restrictions
    n = 2000
    decl = "".join(f"Declaration(Class(<urn:C{i}>))\n" for i in range(1, n + 1))
    ont = write(tmp_path / "o.owl", "Ontology(\n" + decl + "Declaration(ObjectProperty(<urn:r>))\n"
                "SubClassOf(<urn:C1> ObjectSomeValuesFrom(<urn:r> <urn:C2>))\n)\n")
    sig = write(tmp_path / "o.sig", " ".join(f"urn:C{i}" for i in range(1, n + 1)) + "\nurn:r\n")
    r = run_oracle(oracle_classes, ont, ont, sig, timeout=60)
    assert r["sampled_missing"] == 0 and 4000 < r["sampled_checked"] <= 8000


def test_oracle_inconsistent_inputs(oracle_classes, tmp_path):
    ont = write(tmp_path / "o.owl", "Ontology(\nDeclaration(Class(<urn:A>))\nSubClassOf(owl:Thing <urn:A>)\n"
                "SubClassOf(<urn:A> owl:Nothing)\n)\n")
    sig = write(tmp_path / "o.sig", "urn:A\n\n")
    empty = write(tmp_path / "empty.owl", "Ontology(\n)\n")
    incons = write(tmp_path / "incons.owl", "Ontology(\nSubClassOf(owl:Thing owl:Nothing)\n)\n")
    assert run_oracle(oracle_classes, ont, empty, sig)["sampled_missing"] == 1
    r = run_oracle(oracle_classes, ont, incons, sig)
    assert (r["unsound"], r["sampled_missing"]) == (0, 0)
    cons = write(tmp_path / "cons.owl", "Ontology(\nDeclaration(Class(<urn:A>))\nSubClassOf(<urn:A> owl:Thing)\n)\n")
    r = run_oracle(oracle_classes, cons, incons, sig)
    assert r["unsound"] == 1


# ---------------------------------------------------------------- run_suite

def test_run_suite_runs_this_checkout_from_any_directory(tmp_path, monkeypatch):
    # a different "gemo" package in the caller's working directory must not be picked up
    fake = tmp_path / "gemo"
    fake.mkdir()
    (fake / "__init__.py").write_text("raise ImportError('wrong checkout')\n")
    (fake / "__main__.py").write_text("raise SystemExit(99)\n")
    monkeypatch.chdir(tmp_path)
    spec = importlib.util.spec_from_file_location("run_suite_under_test", os.path.join(HERE, "run_suite.py"))
    run_suite = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(run_suite)
    assert os.path.realpath(run_suite.loaded_gemo()) == os.path.realpath(os.path.join(ROOT, "gemo"))
    p = subprocess.run([sys.executable, "-m", "gemo", "--help"], stdout=subprocess.PIPE,
                       stderr=subprocess.PIPE, **run_suite.gemo_process())
    assert p.returncode == 0


def test_oracle_reads_signature_lines_strictly(oracle_classes, tmp_path):
    # as GeMo's load_signature: line 1 = concept names only, line 2 = role names only
    ont = write(tmp_path / "o.owl", "Ontology(\nDeclaration(Class(<urn:A>)) Declaration(Class(<urn:B>))\n"
                "Declaration(ObjectProperty(<urn:r>))\nSubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:r> <urn:B>))\n)\n")
    empty = write(tmp_path / "empty.owl", "Ontology(\n)\n")
    # urn:r on line 1 is not a concept name: Sigma = {A, B}, nothing to lose
    sig = write(tmp_path / "o.sig", "urn:A urn:B urn:r owl:Thing\n\n")
    assert run_oracle(oracle_classes, ont, empty, sig)["sampled_missing"] == 0
    # on line 2 it is a role name: A <= Er.top is lost
    sig = write(tmp_path / "o2.sig", "urn:A urn:B\nurn:r urn:A\n")
    assert run_oracle(oracle_classes, ont, empty, sig)["sampled_missing"] > 0
    # further lines: a class if there is one, else a role
    sig = write(tmp_path / "o3.sig", "\n\nurn:A urn:r\n")
    assert run_oracle(oracle_classes, ont, empty, sig)["sampled_missing"] > 0
