"""End-to-end GeMo: ontology file + signature file -> general module gm*.

    from gemo import compute_general_module
    result = compute_general_module("examples/test.owl", "examples/sig_test")
    print(result.gm_star)          # OWL functional syntax of gm*_Sigma(O)
"""
import os
import shutil
import tempfile
import time
from dataclasses import dataclass, field
from typing import List, Optional

from .hypergraph_ont import CLAUSES_JAR, run_java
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

    def summary(self):
        d = {"status": self.status, "message": self.message, "time_seconds": round(self.time_seconds, 3),
             "ignored_signature_names": self.ignored_signature_names}
        d.update({k: v for k, v in self.stats.items() if k != "deductive_module_clauses"})
        return d


def normalise(ontology_path, clauses_path, timeout=None):
    """cl(O): clausal normal form with definers, computed by the bundled Ont2clauses.jar."""
    run_java([CLAUSES_JAR, os.path.abspath(ontology_path), os.path.abspath(clauses_path)], timeout=timeout)
    if not os.path.exists(clauses_path):
        raise RuntimeError(f"normalisation produced no output for {ontology_path}")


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
    workspace = workspace or tempfile.mkdtemp(prefix="gemo-run-")
    os.makedirs(workspace, exist_ok=True)
    result = GeMoResult(status="error")
    try:
        deadline = None if not timeout else start + timeout
        clauses = os.path.join(workspace, "clauses.txt")
        normalise(ontology_path, clauses, timeout=timeout)

        h = traversalH(clauses)
        h.workspace = os.path.join(workspace, "hypergraph")
        h.deadline = deadline
        result.ignored_signature_names = h.load_signature(signature_path)

        p_star = os.path.join(workspace, "gmStar.owl")
        p_gm = os.path.join(workspace, "gm.owl") if general_module else None
        try:
            stats = _with_deadline(lambda: h.main(path_gm_star=p_star, path_gm=p_gm), deadline)
        except GeMoTimeout as e:
            result.status, result.message = "timeout", str(e)
            return result

        result.stats = stats
        result.gm_star = _read(p_star)
        result.gm = _read(p_gm) if p_gm else None
        if deductive_module:
            result.deductive_module = deductive_module_axioms(
                h, stats["deductive_module_clauses"], ontology_path, workspace)
        result.status = "ok"
        return result
    except Exception as e:  # reported to the caller in the result
        LOGGER.debug("GeMo failed", exc_info=True)
        result.status, result.message = "error", f"{type(e).__name__}: {e}"
        return result
    finally:
        result.time_seconds = time.time() - start
        if own_workspace and not keep_workspace:
            shutil.rmtree(workspace, ignore_errors=True)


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
