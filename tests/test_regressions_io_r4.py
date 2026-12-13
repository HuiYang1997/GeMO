"""Regression tests for the input/output defects of the fourth audit round (group io).

Run with:  python -m pytest tests   (needs Java on the PATH)
"""
import http.server
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import threading
import time
import zipfile

import pytest

from gemo import api as gemo_api
from gemo import cli as gemo_cli
from gemo import compute_general_module
from gemo import hypergraph_ont
from gemo.api import TOOLS_JAR, java_path
from gemo.hypergraph_ont import CLAUSES_JAR

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
F = "Ontology(\n SubClassOf(<urn:A> <urn:B>)\n)\n"
F_SIG = "urn:A urn:B\n\n"
posix_only = pytest.mark.skipif(os.name != "posix", reason="POSIX file names, signals and FIFOs")


def write(path, text, mode="w"):
    with open(path, mode, encoding="utf-8", newline="") as f:
        f.write(text)
    return str(path)


def lines(text, *prefixes):
    return sorted(l for l in text.split("\n") if l.startswith(prefixes))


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
    kw.setdefault("stderr", subprocess.PIPE)
    return subprocess.run([sys.executable, "-m", "gemo"] + args, cwd=str(cwd), env=env(), timeout=300, **kw)


# ---------------------------------------------------------------- the snapshot (GemoTools)

def test_prefix_abbreviation_keeps_distinct_iris(tmp_path):
    # deductive-module#1: xml: is http://www.w3.org/XML/1998/namespace (no separator); the OWL
    # API wrote both classes below as xml:B, so one axiom was lost (also in gm*)
    x = "http://www.w3.org/XML/1998/namespace"
    ont = f"Ontology(\n SubClassOf(<urn:A> <{x}X:B>)\n SubClassOf(<urn:A> <{x}B>)\n)\n"
    result = gemo(tmp_path, ont, f"urn:A {x}X:B {x}B\n\n", general_module=True)
    assert result.stats["dm"]["axioms"] == 2
    assert f"SubClassOf(<urn:A> <{x}X:B>)" in result.deductive_module
    for text in (result.gm_star, result.gm):
        assert len(lines(text, "SubClassOf(")) == 2


PLAIN = "Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n"


def test_typed_plain_literals_are_copied_exactly(tmp_path):
    # io-api-plugin#3, deductive-module#3: "v@EN"^^rdf:PlainLiteral (tag EN as written) and
    # "memo@en@"^^rdf:PlainLiteral (empty tag) were written as "v"@EN / "memo@en"^^rdf:langString,
    # which read back as other literals; the changed declarations went into dm unchecked
    ont = (PLAIN + "Ontology(\n"
           " Declaration(Annotation(<urn:note> \"v@EN\"^^rdf:PlainLiteral) Class(<urn:A>))\n"
           " Declaration(Annotation(<urn:note> \"memo@en@\"^^rdf:PlainLiteral) Class(<urn:B>))\n"
           " SubClassOf(Annotation(<urn:note> \"x@\"^^rdf:PlainLiteral) <urn:A> <urn:B>)\n)\n")
    result = gemo(tmp_path, ont, F_SIG)
    dm = result.deductive_module
    assert '"v@EN"^^' in dm and '"memo@en@"^^' in dm and '"x@"^^' in dm
    assert '"v"@en' not in dm and '"memo"@en' not in dm


def test_declarations_of_entities_of_copied_declarations(tmp_path):
    # deductive-module#8: the declaration of <urn:p>, used only in A's declaration, was missing
    ont = ("Ontology(\n Declaration(AnnotationProperty(<urn:p>))\n"
           " Declaration(Annotation(<urn:p> \"x\") Class(<urn:A>))\n Declaration(Class(<urn:B>))\n"
           " SubClassOf(<urn:A> <urn:B>)\n)\n")
    dm = gemo(tmp_path, ont, F_SIG).deductive_module
    assert "Declaration(AnnotationProperty(<urn:p>))" in dm


def test_many_renamed_names_in_one_axiom(tmp_path):
    # io-api-plugin#14: OWLEntityRenamer copied an axiom once per renamed name in it (quadratic)
    n = 300
    ont = ("Ontology(\n SubClassOf(<urn:A> ObjectUnionOf("
           + " ".join(f"<Eurn:r._D{i}>" for i in range(1, n + 1)) + "))\n)\n")
    sig = "urn:A " + " ".join(f"Eurn:r._D{i}" for i in range(1, n + 1)) + "\n\n"
    result = gemo(tmp_path, ont, sig)
    assert result.stats["dm"]["axioms"] == 1
    assert "<Eurn:r._D300>" in result.deductive_module and "<Eurn:r._D300>" in result.gm_star


def snapshot_java(*args):
    return subprocess.run(["java", "-cp", os.pathsep.join([CLAUSES_JAR, TOOLS_JAR]), "GemoTools", "snapshot"]
                          + list(args), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)


@posix_only
def test_file_names_that_java_cannot_open_exactly_are_refused(tmp_path):
    # io-api-plugin#1: Java decoded b'\xff.owl' on its command line to U+FFFD.owl, another file
    bad = os.path.join(os.fsencode(str(tmp_path)), b"\xff.owl")
    with open(bad, "w") as f:
        f.write(F.replace("<urn:A> <urn:B>", "<urn:A> <urn:B>"))
    write(tmp_path / "�.owl", F.replace("<urn:A> <urn:B>", "<urn:B> <urn:A>"))
    sig = write(tmp_path / "s.sig", F_SIG)
    with pytest.raises(ValueError):
        compute_general_module(os.fsdecode(bad), sig)
    # GemoTools itself refuses a path that is not UTF-8 (whatever the caller checked)
    p = snapshot_java(bad.hex(), java_path(sig), java_path(str(tmp_path / "out")))
    assert p.returncode != 0 and not (tmp_path / "out" / "snapshot.owl").exists()
    # a UTF-8 name is read as such
    good = write(tmp_path / "é ü.owl", F)
    result = compute_general_module(good, sig)
    assert result.status == "ok" and "SubClassOf(<urn:A> <urn:B>)" in result.gm_star


def test_root_document_must_be_the_file_checked(tmp_path, monkeypatch):
    # io-api-plugin#1: the identity of the file that Java read is compared with the checked one
    real = gemo_api.resolve_input
    monkeypatch.setattr(gemo_api, "resolve_input",
                        lambda p: (real(p)[0], (0, 0)) if str(p).endswith(".owl") else real(p))
    o = write(tmp_path / "o.owl", F)
    s = write(tmp_path / "s.sig", F_SIG)
    result = compute_general_module(o, s)
    assert result.status == "error" and "replaced" in result.message


def test_documents_list_without_end_record_is_incomplete(tmp_path):
    # io-api-plugin#10: an empty or truncated documents.txt counted as a complete list
    d = tmp_path / "snapshot"
    d.mkdir()
    entry = "F\t" + "/x.owl".encode().hex() + "\t1\t2\n"   # (with the identity of the file read)
    for text, complete in (("", False), (entry, False), (entry + "E\t1\n", True), (entry + "E\t2\n", False)):
        write(d / "documents.txt", text)
        assert gemo_api.read_documents(str(tmp_path))[1] is complete, text


def test_jar_import_protects_the_archive(tmp_path):
    # io-api-plugin#8: the archive is found at the first !/ (as by the JDK), not the last
    jar = tmp_path / "input.jar"
    with zipfile.ZipFile(jar, "w") as z:
        z.writestr("dir!/child.owl", F)
    before = jar.read_bytes()
    write(tmp_path / "root.owl", f"Ontology(\n Import(<jar:file:{jar}!/dir!/child.owl>)\n)\n")
    write(tmp_path / "s.sig", F_SIG)
    p = cli(["root.owl", "s.sig", "-o", "result.owl", "--summary", str(jar)], tmp_path)
    assert p.returncode == 1 and jar.read_bytes() == before
    assert b"is a document of the input" in p.stderr


def test_redirect_to_a_local_file_protects_the_file(tmp_path):
    # io-api-plugin#9: the OWL API follows an HTTP redirect to file: itself
    child = write(tmp_path / "child.owl", F)

    class Redirect(http.server.BaseHTTPRequestHandler):
        def do_GET(self):
            self.send_response(302)
            self.send_header("Location", "file://" + child)
            self.end_headers()

        def log_message(self, *a):
            pass

    server = http.server.HTTPServer(("127.0.0.1", 0), Redirect)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    try:
        write(tmp_path / "root.owl", f"Ontology(\n Import(<http://127.0.0.1:{server.server_port}/child.owl>)\n)\n")
        write(tmp_path / "s.sig", F_SIG)
        p = cli(["root.owl", "s.sig", "-o", "result.owl", "--summary", child], tmp_path)
    finally:
        server.shutdown()
    assert p.returncode == 1 and open(child).read() == F
    assert b"is a document of the input" in p.stderr


# ---------------------------------------------------------------- the command line

def test_signature_file_named_dash(tmp_path):
    # io-api-plugin#4: the input '-' was taken for the standard output
    write(tmp_path / "o.owl", F)
    write(tmp_path / "-", F_SIG)
    p = cli(["o.owl", "-", "-o", "./-"], tmp_path)
    assert p.returncode == 2 and open(tmp_path / "-").read() == F_SIG
    p = cli(["o.owl", "-", "-o", "-"], tmp_path)   # stdout is a pipe, not the signature file
    assert p.returncode == 0 and b"SubClassOf(<urn:A> <urn:B>)" in p.stdout


@posix_only
def test_input_paths_are_resolved_strictly(tmp_path):
    # io-api-plugin#5: missing/../s.sig and s.sig/ were accepted as s.sig, but not protected
    write(tmp_path / "o.owl", F)
    write(tmp_path / "s.sig", F_SIG)
    for spelling in ("missing/../s.sig", "s.sig/"):
        p = cli(["o.owl", spelling, "-o", "s.sig"], tmp_path)
        assert p.returncode == 1 and open(tmp_path / "s.sig").read() == F_SIG, spelling


def test_moved_input_is_still_protected(tmp_path, monkeypatch):
    # io-api-plugin#6: the input moved onto the output path during the run
    o = write(tmp_path / "o.owl", F)
    s = write(tmp_path / "s.sig", F_SIG)
    real = gemo_cli.compute_general_module

    def run_and_move(*a, **kw):
        result = real(*a, **kw)
        os.rename(o, tmp_path / "result.owl")
        write(o, F)
        return result

    monkeypatch.setattr(gemo_cli, "compute_general_module", run_and_move)
    monkeypatch.chdir(tmp_path)
    assert gemo_cli.main([o, s, "-o", "result.owl", "--deductive-module", "dm.owl"]) == 1
    assert open(tmp_path / "result.owl").read() == F and not os.path.exists(tmp_path / "dm.owl")


@posix_only
def test_summary_through_stdout_into_a_document_of_unknown_input(tmp_path):
    # io-api-plugin#7: with the documents unknown, the summary went into a non-empty stdout file
    child = write(tmp_path / "child.owl", F)
    write(tmp_path / "root.owl", f"Ontology(\n Import(<file://{child}>)\n)\n")
    with open(child, "a") as out:
        p = cli(["root.owl", "missing.sig", "--summary", "-"], tmp_path, stdout=out)
    assert p.returncode == 1 and open(child).read() == F
    with open(tmp_path / "new.json", "w") as out:   # an empty file (truncated by the shell): written
        p = cli(["root.owl", "missing.sig", "--summary", "-"], tmp_path, stdout=out)
    assert json.load(open(tmp_path / "new.json"))["status"] == "error"


@posix_only
def test_stderr_file_is_not_an_output(tmp_path):
    # io-api-plugin#17: the diagnostics were appended to the ontology just written
    write(tmp_path / "o.owl", F)
    write(tmp_path / "s.sig", F_SIG)
    with open(tmp_path / "result.owl", "a") as err:
        p = cli(["o.owl", "s.sig", "-o", "result.owl"], tmp_path, stderr=err)
    assert p.returncode == 2
    assert "standard error" in open(tmp_path / "result.owl").read()


def test_publication_after_the_deadline_is_a_timeout(tmp_path):
    # io-api-plugin#11: a regular file was written after the deadline
    out = write(tmp_path / "out.owl", "old")
    with pytest.raises(gemo_cli._WriteTimeout):
        gemo_cli._publish([("output", out, "new")], (), [], False, time.monotonic() - 1)
    assert open(out).read() == "old"


@posix_only
def test_failed_summary_after_a_publication_timeout_exits_1(tmp_path):
    # io-api-plugin#20
    write(tmp_path / "o.owl", F)
    write(tmp_path / "s.sig", F_SIG)
    os.mkfifo(tmp_path / "pipe")
    p = cli(["o.owl", "s.sig", "-o", "pipe", "--timeout", "8", "--summary", "missing-dir/report.json"], tmp_path)
    assert p.returncode == 1, p.stderr


def test_bytes_paths(tmp_path, monkeypatch):
    # io-api-plugin#21: bytes paths raised TypeError (and left the workspace behind)
    write(tmp_path / "o.owl", F)
    write(tmp_path / "s.sig", F_SIG)
    monkeypatch.chdir(tmp_path)
    result = compute_general_module(b"o.owl", b"s.sig")
    assert result.status == "ok" and "SubClassOf(<urn:A> <urn:B>)" in result.gm_star
    assert all(isinstance(d, str) for d in result.input_documents)


def test_role_named_owl_thing_on_line_1_is_reported(tmp_path):
    # io-api-plugin#22: owl:Thing on line 1 named a role of the ontology, silently dropped
    ont = "Ontology(\n SubClassOf(<urn:A> ObjectSomeValuesFrom(<owl:Thing> <urn:B>))\n)\n"
    result = gemo(tmp_path, ont, "urn:A urn:B owl:Thing\n\n")
    assert result.ignored_signature_names == ["owl:Thing"]


def test_bracketed_name_with_leading_bom_character(tmp_path):
    # io-api-plugin#15: the plugin now writes <IRI>, so U+FEFF at the start of the file is part of
    # the first name, not a byte order mark
    ont = "Ontology(\n SubClassOf(<﻿A> <urn:B>)\n)\n"
    result = gemo(tmp_path, ont, "<﻿A> <urn:B>\n\n")
    assert "SubClassOf(<﻿A> <urn:B>)" in result.deductive_module


@posix_only
def test_sigterm_while_stopping_a_child_does_not_orphan_it():
    # io-api-plugin#12: SystemExit raised while _stop waited for the child left it running
    child = subprocess.Popen([sys.executable, "-c", "import signal, time; signal.signal(signal.SIGTERM, "
                              "signal.SIG_IGN); print(flush=True); time.sleep(60)"], stdout=subprocess.PIPE)
    child.stdout.readline()   # SIGTERM is ignored from now on
    previous = signal.signal(signal.SIGTERM, hypergraph_ont.sigterm_exit)
    timer = threading.Timer(0.5, os.kill, (os.getpid(), signal.SIGTERM))
    try:
        timer.start()
        with pytest.raises(SystemExit):
            hypergraph_ont._stop(child)
    finally:
        timer.cancel()
        signal.signal(signal.SIGTERM, previous)
        if child.poll() is None:
            child.kill()
            child.wait()
            pytest.fail("the child process was left running")
    child.stdout.close()


# ---------------------------------------------------------------- oracle and suite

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
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=120, check=True)
    r = json.loads([line for line in p.stdout.split(b"\n") if line.startswith(b"{")][-1])
    return r["not_in_O"], r["not_in_O_all_axioms"], r["subset_search_incomplete"]


def test_oracle_matches_many_anonymous_annotation_values(oracle_classes, tmp_path):
    # io-api-plugin#13, deductive-module#7: at most 7 anonymous individuals per axiom were tried
    sig = write(tmp_path / "s.sig", "urn:A urn:B urn:C\n\n")
    same = "".join(f" Annotation(<urn:p> _:x{i})\n" for i in range(10))
    distinct = "".join(f" Annotation(<urn:p{i}> _:x{i})\n" for i in range(8))
    shared = f"Ontology(\n SubClassOf(\n{same} <urn:A> <urn:B>)\n SubClassOf(Annotation(<urn:q> _:x3) <urn:B> <urn:C>)\n)\n"
    for name, text in (("same", f"Ontology(\n SubClassOf(\n{same} <urn:A> <urn:B>)\n)\n"),
                       ("distinct", f"Ontology(\n SubClassOf(\n{distinct} <urn:A> <urn:B>)\n)\n"),
                       ("shared", shared)):
        o = write(tmp_path / f"{name}.owl", text)
        assert run_oracle(oracle_classes, o, o, sig) == (0, 0, False), name
    # the shared individual split in two: not a subset
    split = write(tmp_path / "split.owl", shared.replace("Annotation(<urn:q> _:x3)", "Annotation(<urn:q> _:y)"))
    assert run_oracle(oracle_classes, tmp_path / "shared.owl", split, sig)[0] == 1


def test_oracle_does_not_rebuild_literals(oracle_classes, tmp_path):
    # deductive-module#6: "memo@en"^^rdf:PlainLiteral is "memo"@en, "memo@en@"^^rdf:PlainLiteral
    # is "memo@en" with an empty tag; the oracle's renamer turned the second into the first
    sig = write(tmp_path / "s.sig", F_SIG)
    o = write(tmp_path / "o.owl", PLAIN + "Ontology(\n SubClassOf(Annotation(<urn:src> _:s) "
              "Annotation(<urn:note> \"memo@en\"^^rdf:PlainLiteral) <urn:A> <urn:B>)\n)\n")
    r = write(tmp_path / "r.owl", PLAIN + "Ontology(\n SubClassOf(Annotation(<urn:src> _:t) "
              "Annotation(<urn:note> \"memo@en@\"^^rdf:PlainLiteral) <urn:A> <urn:B>)\n)\n")
    assert run_oracle(oracle_classes, o, r, sig) == (1, 1, False)


def pin_java_locale(monkeypatch):
    """The JVMs of the test (GeMo's and the oracle's) format times in one known locale (en-US),
    whatever the locale of the machine (the default SimpleDateFormat of the JVM is that of the
    locale: e.g. 13.12.26, 06:59 in German)."""
    flags = "-Duser.language=en -Duser.country=US -Duser.language.format=en -Duser.country.format=US"
    monkeypatch.setenv("JAVA_TOOL_OPTIONS", (os.environ.get("JAVA_TOOL_OPTIONS", "") + " " + flags).strip())


def other_time(stamp):
    """Another valid time in the same format as stamp: the minutes changed."""
    m = list(re.finditer(r"(\d{1,2}):(\d{2})", stamp))[-1]
    return stamp[:m.start(2)] + "%02d" % ((int(m.group(2)) + 1) % 60) + stamp[m.end(2):]


def test_oracle_ignores_parse_time_stamps(oracle_classes, tmp_path, monkeypatch):
    pin_java_locale(monkeypatch)
    # io-api-plugin#18: the OWL API annotates the axiom that replaces DisjointClasses(A A) with
    # the time of parsing
    o = write(tmp_path / "o.owl", "Ontology(\n DisjointClasses(<urn:A> <urn:A>)\n SubClassOf(<urn:B> <urn:A>)\n)\n")
    sig = write(tmp_path / "s.sig", F_SIG)
    result = compute_general_module(o, sig, timeout=300)
    assert result.status == "ok"
    dm = result.deductive_module
    assert "Generated by the OWL API" in dm
    # another valid time in the same format (only the time of a generated annotation is ignored)
    stamp = re.search(r'https://github.com/owlcs/owlapi/ on ([^"]*)"', dm).group(1)
    shifted = write(tmp_path / "dm.owl", dm.replace(stamp, other_time(stamp)))
    assert run_oracle(oracle_classes, o, shifted, sig) == (0, 0, False)


def load_run_suite():
    import importlib.util
    spec = importlib.util.spec_from_file_location("run_suite_r4", os.path.join(HERE, "run_suite.py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@posix_only
def test_suite_hard_timeout_stops_the_whole_process_group(tmp_path):
    # io-api-plugin#19: subprocess.run(timeout=) killed GeMo only, not its JVMs
    marker = tmp_path / "alive"
    script = ("import signal, subprocess, sys, time\n"
              "subprocess.Popen([sys.executable, '-c', 'import signal, time, sys; "
              "signal.signal(signal.SIGTERM, signal.SIG_IGN); open(sys.argv[1], \"w\").close(); "
              "time.sleep(60); open(sys.argv[1], \"w\").write(\"survived\")', sys.argv[1]])\n"
              "time.sleep(60)\n")
    code, _, _ = load_run_suite().run_group([sys.executable, "-c", script, str(marker)], 2)
    assert code is None
    assert marker.exists()   # the grandchild had started
    out = subprocess.run(["pgrep", "-f", str(marker)], stdout=subprocess.PIPE).stdout
    assert out.strip() == b"", "a process of the case survived the hard time-out"
