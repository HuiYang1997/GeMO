"""The command line gives the same gm*, gm and dm on every run of the same input (audit round 7:
dm depended on Python's per-process string-hash randomisation and on the order in which the
snapshot wrote the axioms)."""
import hashlib
import os
import subprocess
import sys

import pytest

P = "http://example.org/gemo-test#"
# setA/case43: equally cheap proofs; before, dm had 2, 3 or 4 axioms depending on the run
ONTOLOGY = """Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(
SubClassOf(<{p}C2> ObjectIntersectionOf(<{p}C1> ObjectSomeValuesFrom(<{p}r0> ObjectComplementOf(<{p}C1>))))
SubClassOf(<{p}C0> ObjectAllValuesFrom(<{p}r0> ObjectSomeValuesFrom(<{p}r0> ObjectComplementOf(<{p}C2>))))
SubClassOf(<{p}C0> ObjectAllValuesFrom(<{p}r0> ObjectIntersectionOf(ObjectUnionOf(<{p}C2> <{p}C1>) ObjectAllValuesFrom(<{p}r0> <{p}C1>))))
EquivalentClasses(<{p}C0> ObjectAllValuesFrom(<{p}r0> ObjectAllValuesFrom(<{p}r0> <{p}C2>)))
SubClassOf(<{p}C2> ObjectIntersectionOf(ObjectSomeValuesFrom(<{p}r0> ObjectSomeValuesFrom(<{p}r0> <{p}C0>)) ObjectSomeValuesFrom(<{p}r0> ObjectAllValuesFrom(<{p}r0> <{p}C0>))))
SubClassOf(<{p}C0> <{p}C0>)
)
""".format(p=P)


@pytest.mark.skipif(os.name != "posix", reason="the command line fixes the hash seed itself on POSIX only")
def test_command_line_runs_are_reproducible(tmp_path):
    (tmp_path / "o.owl").write_text(ONTOLOGY)
    (tmp_path / "s.sig").write_text(f"{P}C0 {P}C2\n\n")
    env = {k: v for k, v in os.environ.items() if k != "PYTHONHASHSEED"}
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    env["PYTHONPATH"] = root + os.pathsep + env.get("PYTHONPATH", "")
    digests = set()
    for i in range(4):
        out = tmp_path / f"run{i}"
        out.mkdir()
        r = subprocess.run([sys.executable, "-m", "gemo", "o.owl", "s.sig", "-o", str(out / "gm.owl"),
                            "--general-module", str(out / "g.owl"), "--deductive-module", str(out / "dm.owl")],
                           cwd=tmp_path, env=env, capture_output=True, timeout=300)
        assert r.returncode == 0, r.stderr.decode()
        digests.add(tuple(hashlib.sha256((out / f).read_bytes()).hexdigest() for f in ("gm.owl", "g.owl", "dm.owl")))
    assert len(digests) == 1
