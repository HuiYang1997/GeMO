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
    return json.loads([line for line in p.stdout.split(b"\n") if line.startswith(b"{")][-1])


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


# ---------------------------------------------------------------- round 3

def load_run_suite():
    spec = importlib.util.spec_from_file_location("run_suite_r3", os.path.join(HERE, "run_suite.py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


SHARED = ("Ontology(\n"
          "SubClassOf(Annotation(<urn:source> _:{0}) <urn:A> <urn:B>)\n"
          "SubClassOf(Annotation(<urn:source> _:{1}) <urn:B> <urn:C>)\n"
          "AnnotationAssertion(<urn:label> _:{2} \"x\")\n)\n")


def test_oracle_compares_blank_nodes_modulo_renaming(oracle_classes, tmp_path):
    # io-api-plugin#13: the OWL API gives the blank nodes of each parse fresh ids
    single = write(tmp_path / "single.owl", "Ontology(\nSubClassOf(Annotation(<urn:source> _:s) <urn:A> <urn:B>)\n)\n")
    sig1 = write(tmp_path / "s1.sig", "urn:A urn:B\n\n")
    r = run_oracle(oracle_classes, single, single, sig1, subset=True)
    assert (r["not_in_O"], r["not_in_O_all_axioms"]) == (0, 0)

    ont = write(tmp_path / "o.owl", SHARED.format("s", "s", "s"))
    sig = write(tmp_path / "o.sig", "urn:A urn:C\n\n")
    cases = {
        "same.owl": (SHARED.format("s", "s", "s"), 0, 0),
        "renamed.owl": (SHARED.format("t", "t", "t"), 0, 0),        # sharing kept: correct
        "logical.owl": ("Ontology(\nSubClassOf(Annotation(<urn:source> _:q) <urn:A> <urn:B>)\n"
                        "SubClassOf(Annotation(<urn:source> _:q) <urn:B> <urn:C>)\n)\n", 0, 0),
        "split.owl": (SHARED.format("a", "b", "a"), 1, 1),          # sharing split
        "split_assertion.owl": (SHARED.format("a", "a", "b"), 0, 1),
    }
    for name, (text, logical, all_axioms) in cases.items():
        r = run_oracle(oracle_classes, ont, write(tmp_path / name, text), sig, subset=True)
        assert (r["not_in_O"], r["not_in_O_ignoring_annotations"], r["not_in_O_all_axioms"]) == \
            (logical, 0, all_axioms), name
    # two blank nodes in O merged into one in the result
    split_o = write(tmp_path / "split_o.owl", SHARED.format("a", "b", "a"))
    r = run_oracle(oracle_classes, split_o, tmp_path / "logical.owl", sig, subset=True)
    assert r["not_in_O"] == 1 and not r["subset_search_incomplete"]


def test_oracle_checks_all_axioms_for_subset(oracle_classes, tmp_path):
    # io-api-plugin#12: declarations and annotation axioms of the result must be in O, exactly
    ont = write(tmp_path / "o.owl", "Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\nOntology(\n"
                "Declaration(Annotation(rdfs:comment \"d\") Class(<urn:A>))\n"
                "AnnotationAssertion(rdfs:label <urn:A> \"a\")\nSubClassOf(<urn:A> <urn:B>)\n)\n")
    sig = write(tmp_path / "o.sig", "urn:A urn:B\n\n")
    exact = write(tmp_path / "exact.owl", "Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\nOntology(\n"
                  "Declaration(Annotation(rdfs:comment \"d\") Class(<urn:A>))\n"
                  "AnnotationAssertion(rdfs:label <urn:A> \"a\")\nSubClassOf(<urn:A> <urn:B>)\n)\n")
    synthesized = write(tmp_path / "synth.owl", "Ontology(\nDeclaration(Class(<urn:A>))\n"
                        "Declaration(Class(<urn:B>))\nSubClassOf(<urn:A> <urn:B>)\n)\n")
    label = write(tmp_path / "label.owl", "Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\nOntology(\n"
                  "AnnotationAssertion(rdfs:label <urn:A> \"b\")\nSubClassOf(<urn:A> <urn:B>)\n)\n")
    r = run_oracle(oracle_classes, ont, exact, sig, subset=True)
    assert (r["not_in_O"], r["not_in_O_all_axioms"]) == (0, 0)
    # A's declaration lacks its annotation, B's is not in O at all
    r = run_oracle(oracle_classes, ont, synthesized, sig, subset=True)
    assert (r["not_in_O"], r["not_in_O_all_axioms"]) == (0, 2)
    assert sum(p.startswith("NOT_IN_O (non-logical axiom): Declaration") for p in r["problems"]) == 2
    r = run_oracle(oracle_classes, ont, label, sig, subset=True)
    assert (r["not_in_O"], r["not_in_O_all_axioms"]) == (0, 1)


def test_oracle_json_survives_control_and_separator_characters(oracle_classes, tmp_path):
    # io-api-plugin#14: diagnostics with U+2028, tab, CR used to break the JSON line
    weird = ["urn:B x", "urn:T\tx", "urn:R\rx", "urn:N\u0085x "]
    ont = write(tmp_path / "o.owl", "Ontology(\n" + "".join(f"SubClassOf(<urn:A> <{w}>)\n" for w in weird) + ")\n")
    sig = write(tmp_path / "o.sig", "urn:A " + " ".join(w for w in weird if "\t" not in w and "\r" not in w)
                + "\n\n")
    bad = write(tmp_path / "bad.owl", "Ontology(\n" + "".join(f"SubClassOf(<{w}> <urn:A>)\n" for w in weird) + ")\n")
    cmd = ["java", "-cp", JAR + os.pathsep + oracle_classes, "GeMoOracle", str(ont), str(bad), str(sig)]
    out = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=120).stdout
    report = [line for line in out.split(b"\n") if line.startswith(b"{")]
    assert len(report) == 1 and report[0].isascii()
    r = json.loads(report[0])
    assert r["unsound"] == 4
    assert all(any(w in p for p in r["problems"]) for w in weird)
    # the suite's reader returns the same record
    rs = load_run_suite()
    r2 = rs.oracle(oracle_classes, str(ont), str(bad), str(sig))
    assert r2["unsound"] == 4 and all(any(w in p for p in r2["problems"]) for w in weird)


def test_run_suite_reports_malformed_oracle_output(monkeypatch):
    rs = load_run_suite()

    class Done:
        returncode = 0
        stdout = b'noise\n{"unsound": 0, "problems": ["\t"]}\n'
    monkeypatch.setattr(rs.subprocess, "run", lambda *a, **k: Done)
    assert "oracle_error" in rs.oracle("c", "o", "r", "s")
    Done.stdout = b'{"unsound": 0, "x": "a\xe2\x80\xa8b"}\nlater line\n'
    assert rs.oracle("c", "o", "r", "s") == {"unsound": 0, "x": "a b"}
    Done.stdout = b"Exception in thread main\n"
    assert "oracle_error" in rs.oracle("c", "o", "r", "s")


def test_run_suite_lists_case_dir_literally_and_resolves_symlinks(tmp_path):
    # io-api-plugin#21 (glob metacharacters) and #7 (symlink followed by ..), and --gm/--dm
    case = ("Ontology(\nDeclaration(Class(<urn:A>)) Declaration(Class(<urn:B>)) Declaration(Class(<urn:C>))\n"
            "SubClassOf(<urn:A> <urn:B>)\nSubClassOf(<urn:B> <urn:C>)\n)\n")
    real = tmp_path / "x" / "cases[1]"
    real.mkdir(parents=True)
    write(real / "case.owl", case)
    write(real / "case.sig", "urn:A urn:C\n\n")
    decoy = tmp_path / "x" / "cases1"         # what the glob pattern 'cases[1]/*.owl' matches
    decoy.mkdir()
    write(decoy / "decoy.owl", "Ontology(\nSubClassOf(<urn:A> <urn:B>)\n)\n")
    write(decoy / "decoy.sig", "urn:A urn:B\n\n")
    (tmp_path / "w").mkdir()
    (tmp_path / "w" / "via").symlink_to(tmp_path / "x" / "sub", target_is_directory=True)
    (tmp_path / "x" / "sub").mkdir()
    out = tmp_path / "results.jsonl"
    p = subprocess.run([sys.executable, os.path.join(HERE, "run_suite.py"), "w/via/../cases[1]", "--jobs", "1",
                        "--dm", "--gm", "--out", str(out)], cwd=str(tmp_path), stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=600)
    assert p.returncode == 0, p.stdout.decode()
    recs = [json.loads(line) for line in out.read_text().splitlines()]
    assert [r["case"] for r in recs] == ["case"]
    assert recs[0]["status"] == "ok"
    for k in ("gm_star", "gm", "dm"):
        assert recs[0][k]["unsound"] == 0 and recs[0][k]["sampled_missing"] == 0, k
    assert recs[0]["dm"]["not_in_O_all_axioms"] == 0


def test_run_suite_counts_lethe_failures_as_inconclusive(tmp_path, monkeypatch):
    # an oracle record whose LETHE check did not complete is not a strict pass
    rs = load_run_suite()
    write(tmp_path / "case.owl", "Ontology(\nSubClassOf(<urn:A> <urn:B>)\n)\n")
    write(tmp_path / "case.sig", "urn:A urn:B\n\n")
    record = {"unsound": 0, "missing": 0, "sampled_missing": 0, "sampled_checked": 1, "sigma_axioms_missing": 0,
              "sigma_axioms_checked": 1, "missing_confirmed": 0, "missing_unresolved": 0,
              "ui_status": "ui_timeout", "ui_size": -1, "result_size": 1, "problems": []}
    monkeypatch.setattr(rs, "oracle", lambda *a, **k: dict(record))

    class Args:
        timeout, dm, gm, gemo_path = 120, False, False, "x"
    Args.strict = False
    rec = rs.run_case(str(tmp_path / "case.owl"), Args, "classes")
    assert rec["status"] == "ok" and rec["lethe_inconclusive"] == ["gm_star:ui_timeout"]
    Args.strict = True
    rec = rs.run_case(str(tmp_path / "case.owl"), Args, "classes")
    assert rec["status"] == "INCONCLUSIVE gm_star:ui_timeout"
    record["ui_status"] = "ok"
    assert rs.run_case(str(tmp_path / "case.owl"), Args, "classes")["status"] == "ok"
    for status in ("ui_has_fresh_names", "ui_error:StackOverflowError"):
        assert rs.lethe_inconclusive({"ui_status": status})
    for status in ("ok", "inconsistent_O", "inconsistent_result"):
        assert not rs.lethe_inconclusive({"ui_status": status})


def has_repeated_operand(text):
    """Whether some ObjectIntersectionOf/ObjectUnionOf of the text has two equal operands."""
    import re
    tokens = re.findall(r'<[^>]*>|"(?:[^"\\]|\\.)*"|[()]|[^\s()<>"]+', text)
    found = []

    def parse(i):  # nodes from tokens[i] to the matching ")"; node = atom or (ctor, args)
        nodes = []
        while i < len(tokens) and tokens[i] != ")":
            if i + 1 < len(tokens) and tokens[i + 1] == "(":
                ctor = tokens[i]
                args, i = parse(i + 2)
                if ctor in ("ObjectIntersectionOf", "ObjectUnionOf") and len(set(args)) < len(args):
                    found.append(ctor)
                nodes.append((ctor, tuple(args)))
            else:
                nodes.append(tokens[i])
                i += 1
        return nodes, i + 1
    parse(0)
    return bool(found)


def test_gen_random_hard_inputs(oracle_classes, tmp_path):
    out = tmp_path / "hard"
    subprocess.run([sys.executable, os.path.join(HERE, "gen_random.py"), str(out), "30", "5", "--hard"], check=True)
    texts = [(out / f"case{i}.owl").read_bytes().decode("utf-8") for i in range(30)]
    whole = "".join(texts)
    for feature in ["\r\n", "\r", "\t", " ", "_:b", "Annotation(Annotation(", "Import(<file:",
                    "<_D", "<Er._D", "(and ", ", ", "Declaration("]:
        assert feature in whole, repr(feature)
    assert any(has_repeated_operand(t) for t in texts)
    # imported ontologies are not cases: every top-level .owl has a .sig
    assert (out / "imports").is_dir()
    assert all((out / (name[:-4] + ".sig")).exists() for name in os.listdir(out) if name.endswith(".owl"))
    # the inputs are valid OWL: the oracle reads them, and an ontology is a subset of itself
    # (with its blank nodes shared between axioms and imports)
    i = next(i for i, t in enumerate(texts) if "Import(" in t and "_:b" in t)
    o = out / f"case{i}.owl"
    r = run_oracle(oracle_classes, o, o, out / f"case{i}.sig", subset=True, timeout=300)
    assert (r["unsound"], r["sampled_missing"], r["not_in_O"], r["not_in_O_all_axioms"]) == (0, 0, 0, 0)
