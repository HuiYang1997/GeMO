"""End-to-end GeMo: ontology file + signature file -> general module gm*.

    from gemo import compute_general_module
    result = compute_general_module("examples/test.owl", "examples/sig_test")
    print(result.gm_star)          # OWL functional syntax of gm*_Sigma(O)
"""
import os
import re
import shutil
import tempfile
import time
from dataclasses import dataclass, field
from typing import List, Optional

from .hypergraph_ont import CLAUSES_JAR, JavaTimeout, remaining, run_java
from .tools import LOGGER


@dataclass
class GeMoResult:
    status: str                              # "ok", "timeout" or "error"
    gm_star: Optional[str] = None            # gm*: optimised general module (OWL functional syntax)
    gm: Optional[str] = None                 # gm: general module of Theorem 4 (if requested)
    deductive_module: Optional[str] = None   # dm: deductive module, a subset of O (if requested)
    stats: dict = field(default_factory=dict)
    ignored_signature_names: List[str] = field(default_factory=list)
    message: str = ""
    time_seconds: float = 0.0
    workspace: Optional[str] = None           # directory of the intermediate files, if kept

    def summary(self):
        d = {"status": self.status, "message": self.message, "time_seconds": round(self.time_seconds, 3),
             "ignored_signature_names": self.ignored_signature_names}
        d.update({k: v for k, v in self.stats.items() if k != "deductive_module_clauses"})
        return d


def normalise(ontology_path, clauses_path, timeout=None):
    """cl(O): clausal normal form with definers, computed by the bundled Ont2clauses.jar."""
    if os.path.exists(clauses_path):
        os.remove(clauses_path)
    run_java([CLAUSES_JAR, os.path.abspath(ontology_path), os.path.abspath(clauses_path)], timeout=timeout)
    if not os.path.exists(clauses_path):
        raise RuntimeError(f"normalisation produced no output for {ontology_path}")


TOOLS_JAR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "jars", "gemo-tools.jar")
_ESCAPED = re.compile(r"<urn:gemo:escaped:[0-9]+>")


def escape_clashing_names(ontology_path, workspace, timeout=None):
    """Ont2clauses prints class names, its definers (_D1) and its role literals (Er._D1) in one
    text format, so classes whose IRI looks like one of these (e.g. the relative IRI _D1) would
    be read as definers. Such classes are renamed to urn:gemo:escaped:N in a copy of the
    ontology. Returns (path of the ontology to use, {escaped IRI: original IRI})."""
    out = os.path.join(workspace, "escaped.owl")
    for stale in (out, out + ".map"):
        if os.path.exists(stale):
            os.remove(stale)
    run_java(["-cp", os.pathsep.join([CLAUSES_JAR, TOOLS_JAR]), "GemoTools", "escape",
              os.path.abspath(ontology_path), out], timeout=timeout)
    mapping = {}
    with open(out + ".map", encoding="utf-8") as f:
        for line in f:
            if line.strip():
                escaped, original = line.rstrip("\n").split("\t", 1)
                mapping[escaped] = original
    if not mapping:  # GemoTools always writes the map; empty = nothing renamed
        return ontology_path, {}
    LOGGER.warning("renamed %d class name(s) that clash with the clausifier's definers: %s",
                   len(mapping), ", ".join(sorted(mapping.values())))
    return out, mapping


def _unescape(text, mapping):
    if text is None or not mapping:
        return text
    return _ESCAPED.sub(lambda m: "<" + mapping.get(m.group(0)[1:-1], m.group(0)[1:-1]) + ">", text)


def compute_general_module(ontology_path, signature_path, *, deductive_module=True, general_module=False,
                           timeout=None, workspace=None, keep_workspace=False):
    """Run GeMo end to end and return a GeMoResult with the result ontologies as text."""
    from .pipeline import traversalH, GeMoTimeout
    from .deductive import deductive_module_axioms

    start = time.time()
    if not os.path.isfile(ontology_path):
        raise FileNotFoundError(ontology_path)
    if not os.path.isfile(signature_path):
        raise FileNotFoundError(signature_path)

    own_workspace = workspace is None
    result = GeMoResult(status="error")
    run_dir = None
    try:
        deadline = None if not timeout else start + timeout
        if own_workspace:
            run_dir = tempfile.mkdtemp(prefix="gemo-run-")
        else:
            # a private directory for this run: earlier runs, concurrent runs and the input
            # files in the supplied directory are never read or overwritten
            os.makedirs(workspace, exist_ok=True)
            run_dir = tempfile.mkdtemp(prefix="run-", dir=workspace)
        ontology, escaped = escape_clashing_names(ontology_path, run_dir, timeout=remaining(deadline))
        clauses = os.path.join(run_dir, "clauses.txt")
        normalise(ontology, clauses, timeout=remaining(deadline))

        h = _with_deadline(lambda: traversalH(clauses), deadline)
        h.workspace = os.path.join(run_dir, "hypergraph")
        h.deadline = deadline
        aliases = {original: esc for esc, original in escaped.items()}
        result.ignored_signature_names = h.load_signature(signature_path, aliases)

        p_star = os.path.join(run_dir, "gmStar.owl")
        p_gm = os.path.join(run_dir, "gm.owl") if general_module else None
        stats = _with_deadline(lambda: h.main(path_gm_star=p_star, path_gm=p_gm), deadline)

        gm_star = _unescape(_read(p_star), escaped)
        gm = _unescape(_read(p_gm), escaped) if p_gm else None
        dm = None
        if deductive_module:
            dm = _unescape(_with_deadline(lambda: deductive_module_axioms(
                h, stats["deductive_module_clauses"], ontology, run_dir, deadline), deadline), escaped)
        result.stats.update(stats)
        result.gm_star, result.gm, result.deductive_module = gm_star, gm, dm
        result.status = "ok"
        return result
    except (GeMoTimeout, JavaTimeout) as e:
        result.status, result.message = "timeout", str(e) or "time limit reached"
        return result
    except Exception as e:  # reported to the caller in the result
        LOGGER.debug("GeMo failed", exc_info=True)
        result.status, result.message = "error", f"{type(e).__name__}: {e}"
        return result
    finally:
        result.time_seconds = time.time() - start
        if run_dir and not keep_workspace:
            shutil.rmtree(run_dir, ignore_errors=True)
        elif run_dir:
            result.workspace = run_dir


def _read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def _with_deadline(fn, deadline):
    """Run fn; turn func_timeout timeouts and an exceeded overall deadline into GeMoTimeout."""
    from func_timeout import FunctionTimedOut, func_timeout
    from .pipeline import GeMoTimeout
    if deadline is None:
        try:
            return fn()
        except FunctionTimedOut as e:
            raise GeMoTimeout(str(e))
    remaining = deadline - time.time()
    if remaining <= 0:
        raise GeMoTimeout("time limit reached")
    try:
        return func_timeout(remaining, fn)
    except FunctionTimedOut:
        raise GeMoTimeout("time limit reached")
