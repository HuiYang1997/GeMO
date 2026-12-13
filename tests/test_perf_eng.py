"""Engineering regressions for the Java helpers, timeouts and deep inputs."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

import pytest

from gemo import api, hypergraph_ont as graph
from gemo.pipeline import GeMoTimeout


def test_one_locality_jvm(tmp_path, monkeypatch):
    axioms = [f"SubClassOf(<urn:A{i}> ObjectSomeValuesFrom(<urn:r{i}> <urn:A{i+1}>))"
              for i in range(5)] + ["SubClassOf(<urn:A5> owl:Nothing)"]
    ont, sig = tmp_path / "o.owl", tmp_path / "sig"
    ont.write_text("Ontology(\n" + "\n".join(axioms) + "\n)")
    sig.write_text("urn:A0\n")
    start = graph._popen
    helpers = []

    def record(cmd):
        p = start(cmd)
        if any(graph.LOCALITY_JAR in arg for arg in cmd):
            helpers.append(p)
        return p

    monkeypatch.setattr(graph, "_popen", record)
    r = api.compute_general_module(ont, sig, general_module=True, timeout=60, workspace=tmp_path)
    assert r.status == "ok", r.message
    assert len(helpers) == 1 and helpers[0].poll() == 0
    for result in (r.gm_star, r.gm):
        assert "SubClassOf(<urn:A0> owl:Nothing)" in result
    assert all(a in r.deductive_module for a in axioms)
    assert not list(tmp_path.glob("run-*"))


def test_timeout_during_child_registration(monkeypatch):
    # The old asynchronous exception landed after creation but before registration.
    children = graph.ChildProcesses()
    started = []

    def delayed(cmd):
        p = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(20)"], stdout=subprocess.PIPE)
        started.append(p)
        time.sleep(0.35)
        return p

    monkeypatch.setattr(graph, "_popen", delayed)
    try:
        with pytest.raises(GeMoTimeout):
            api._with_deadline(lambda: graph.run_java(["test.jar"]), time.time() + 0.15, children)
        children.terminate()
        assert len(started) == 1 and started[0].poll() is not None
    finally:
        for p in started:
            p.kill()
            p.wait()
            p.stdout.close()


def test_deep_locality_key():
    for op in ("ObjectIntersectionOf", "ObjectUnionOf"):
        a = (op + "(<urn:B> ") * 5000 + "<urn:A>" + ")" * 5000
        b = (op + "(") * 5000 + "<urn:A>" + " <urn:B>)" * 5000
        assert graph.canonical_axiom(a) in {graph.canonical_axiom(b)}
    x = "ObjectSomeValuesFrom(<urn:r> " * 20000 + "<urn:A>" + ")" * 20000
    assert graph.canonical_axiom(x) != graph.canonical_axiom(x.replace("urn:A", "urn:B"))


@pytest.fixture
def deep_input(tmp_path):
    ont, sig = tmp_path / "deep.owl", tmp_path / "sig"
    x = "ObjectSomeValuesFrom(<urn:r> " * 20000 + "<urn:B>" + ")" * 20000
    ont.write_text("Ontology(SubClassOf(<urn:A> " + x + "))")
    sig.write_text("urn:A urn:B\nurn:r\n")
    return str(ont), str(sig)


def test_bundled_depth_error(tmp_path, deep_input):
    out = tmp_path / "result.owl"
    p = subprocess.run([sys.executable, "-m", "gemo", *deep_input, "-o", str(out)],
                       capture_output=True, timeout=30)
    assert p.returncode == 1 and not out.exists()
    assert b"nested too deeply" in p.stderr and b"\tat " not in p.stderr and b"Traceback" not in p.stderr


@pytest.mark.skipif(not shutil.which("javac"), reason="requires JDK")
def test_java_stacks(tmp_path, deep_input):
    # Exercise the renderer and matcher directly, beyond what the bundled parser can load.
    src = tmp_path / "Depth.java"
    src.write_text("""
import java.util.*;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
class Depth {
    static class Axioms extends ArrayList<OWLAxiom> {
        int depth;
        public OWLAxiom get(int i) {
            if (i == size() - 1) depth = Math.max(depth, Thread.currentThread().getStackTrace().length);
            return super.get(i);
        }
    }
    public static void main(String[] args) throws Exception {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLDataFactory f = m.getOWLDataFactory();
        OWLClass a = f.getOWLClass(IRI.create("urn:A"));
        OWLObjectProperty r = f.getOWLObjectProperty(IRI.create("urn:r"));
        OWLClassExpression x = a;
        for (int i = 0; i < 5000; i++)
            x = f.getOWLObjectIntersectionOf(a, f.getOWLObjectSomeValuesFrom(r, x));
        java.io.StringWriter w = new java.io.StringWriter();
        x.accept(new GemoTools.Renderer(m.createOntology(), w));
        if (w.toString().length() != 5000 * 60 + 7) throw new AssertionError(w.toString().length());

        Axioms o = new Axioms();
        for (int i = 0; i < 2000; i++)
            o.add(f.getOWLClassAssertionAxiom(f.getOWLClass(IRI.create("urn:A" + i)),
                                              f.getOWLAnonymousIndividual("a" + i)));
        GeMoOracle.AnonMatcher matcher = new GeMoOracle.AnonMatcher(m, o, o, true);
        if (!matcher.unmatched.isEmpty() || matcher.incomplete || o.depth > 100)
            throw new AssertionError(o.depth);
    }
}
""")
    oracle = Path(__file__).parent / "oracle" / "GeMoOracle.java"
    cp = os.pathsep.join([graph.CLAUSES_JAR, api.TOOLS_JAR, str(tmp_path)])
    subprocess.run(["javac", "-nowarn", "-cp", cp, "-d", str(tmp_path), str(oracle), str(src)], check=True)
    subprocess.run(["java", "-cp", cp, "Depth"], check=True, timeout=30)
    ont, sig = deep_input
    p = subprocess.run(["java", "-cp", cp, "GeMoOracle", ont, ont, sig], capture_output=True, timeout=30)
    assert p.returncode == 1 and b"nested too deeply" in p.stderr and b"\tat " not in p.stderr
