"""End-to-end GeMo: ontology file + signature file -> general module gm*.

    from gemo import compute_general_module
    result = compute_general_module("examples/test.owl", "examples/sig_test")
    print(result.gm_star)          # OWL functional syntax of gm*_Sigma(O)
"""
import math
import os
import re
import shutil
import stat
import sys
import tempfile
import threading
import time
from dataclasses import dataclass, field
from typing import List, Optional

from .hypergraph_ont import (CLAUSES_JAR, ChildProcesses, JavaStackOverflow, JavaTimeout, _Launching,
                             remaining, run_java)
from .tools import LOGGER


@dataclass
class GeMoResult:
    status: str                              # "ok", "timeout" or "error"
    gm_star: Optional[str] = None            # gm*: optimised general module (OWL functional syntax)
    gm: Optional[str] = None                 # gm: general module of Theorem 4 (if requested)
    deductive_module: Optional[str] = None   # dm: deductive module, a subset of O (if requested)
    stats: dict = field(default_factory=dict)
    ignored_signature_names: List[str] = field(default_factory=list)
    input_documents: List[str] = field(default_factory=list)  # local files read (imports closure)
    # (st_dev, st_ino) of the input files as they were read (the ontology and signature files,
    # and the local documents of the imports closure): they stay protected if the files are
    # moved or replaced afterwards
    input_identities: List[tuple] = field(default_factory=list)
    # True once input_documents is known to list every local file of the input (the run read
    # the imports closure and could locate each of its documents)
    input_documents_complete: bool = False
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


def _unhex(text):
    return bytes.fromhex(text).decode("utf-8")


def java_path(path):
    """A path argument of GemoTools: the bytes of the path, hex-encoded (the JVM would decode a
    path on its command line with the platform encoding and replace what it cannot decode, so
    that it could open another file; GemoTools refuses a path it cannot open exactly)."""
    return os.fsencode(path).hex()


@dataclass
class Snapshot:
    """What GemoTools snapshot wrote: the one copy of the input (imports closure, flattened)
    that GeMo reads after the first Java pass, and what was learned when reading the input."""
    path: str                                  # snapshot.owl
    map_path: str                              # snapshot.map (renamings, read by write-module)
    aliases: dict                              # {alias IRI: ('C' | 'R', original IRI)}
    classes: set                               # class IRIs of O (original names)
    roles: set                                 # object property IRIs of O (original names)
    documents: list                            # local files of the imports closure
    documents_complete: bool                   # every document of the closure is located
    identities: set = field(default_factory=set)   # (st_dev, st_ino) of the documents, as read
    root: Optional[tuple] = None               # (st_dev, st_ino) of the root document read

    def internal_names(self):
        """(class names, role names) of the snapshot, i.e. the names the clauses may use."""
        renamed = {(k, o) for k, o in self.aliases.values()}
        c = {x for x in self.classes if ('C', x) not in renamed}
        r = {x for x in self.roles if ('R', x) not in renamed}
        c |= {a for a, (k, _) in self.aliases.items() if k == 'C'}
        r |= {a for a, (k, _) in self.aliases.items() if k == 'R'}
        return c, r


def take_snapshot(ontology_path, signature_path, workspace, timeout=None, check=True):
    """Read the ontology (and its imports) once: GemoTools snapshot writes a flattened copy in
    which the classes and roles that the clause format cannot represent (names that look like
    the clausifier's definers _D1 or role literals Er._D1, names with ', ' or line breaks, ...)
    are renamed to fresh IRIs, the typed signature of O and the documents of its imports
    closure. check: also read the snapshot back, fail if it does not reproduce the logical
    content of the input, and record the axioms that it does not reproduce exactly
    (inexact.txt, needed for the deductive module)."""
    out = snapshot_dir(workspace)
    run_java(["-cp", os.pathsep.join([CLAUSES_JAR, TOOLS_JAR]), "GemoTools", "snapshot",
              java_path(ontology_path), java_path(signature_path), java_path(out)] + (["check"] if check else []),
             timeout=timeout)
    aliases, classes, roles = {}, set(), set()
    with open(os.path.join(out, "snapshot.map"), encoding="utf-8") as f:
        for line in f:
            if line.strip():
                kind, alias, original = line.rstrip("\n").split("\t")
                aliases[alias] = (kind, _unhex(original))
    with open(os.path.join(out, "signature.txt"), encoding="utf-8") as f:
        for line in f:
            if line.strip():
                kind, name = line.rstrip("\n").split("\t")
                (classes if kind == 'C' else roles).add(_unhex(name))
    documents, complete, identities, root = read_documents(workspace, ontology_path)
    if aliases:
        LOGGER.warning("renamed %d name(s) that the clause format cannot represent: %s",
                       len(aliases), ", ".join(sorted(repr(o) for _, o in aliases.values())))
    kinds = []
    if check:
        with open(os.path.join(out, "inexact.txt"), encoding="utf-8") as f:
            kinds = [line.split("\t", 1)[0] for line in f if line.strip()]
    if kinds:
        LOGGER.warning("OWL functional syntax does not reproduce %d axiom(s) of the input exactly "
                       "(%d lost; their logical content is reproduced); the deductive module cannot contain them",
                       kinds.count("I"), kinds.count("L"))
    return Snapshot(os.path.join(out, "snapshot.owl"), os.path.join(out, "snapshot.map"),
                    aliases, classes, roles, documents, complete, identities, root)


def snapshot_dir(workspace):
    return os.path.join(workspace, "snapshot")


def read_documents(workspace, root_path=None):
    """(local files of the imports closure, whether that list is complete, {(st_dev, st_ino)} of
    these files as GemoTools found them, (st_dev, st_ino) of the root document it read or None),
    as written by GemoTools snapshot as soon as it has read the input; ([], False, set(), None)
    if it has not got that far. A list without its end record "E" (number of records) is
    incomplete, and so is a list with a file read whose identity is not known (GemoTools takes
    it from the unix file attributes: none on Windows, or no file was there when the OWL API
    read the document), as a moved document could not be recognised; except the root document
    root_path (the ontology file, resolved): its identity was taken before it was read, and
    compute_general_module checks, once the snapshot is read, that the file at its path still
    has that identity (so the file read, if it was replaced before GemoTools read it, would have
    been found at its path); pass root_path only with that check. So on Windows a run whose
    ontology imports local files never counts its list as complete (an existing file is then not
    overwritten, see the command line)."""
    documents, identities, root, complete, records, end = [], set(), None, True, 0, None
    try:
        with open(os.path.join(snapshot_dir(workspace), "documents.txt"), encoding="utf-8") as f:
            for line in f:
                if not line.strip():
                    continue
                fields = line.rstrip("\n").split("\t")
                kind = fields[0]
                if kind == "E":
                    end = int(fields[1])
                    continue
                records += 1
                if kind == "R":
                    root = _file_id(fields[1], fields[2])
                    identities.add(root)
                elif kind == "F":
                    documents.append(_unhex(fields[1]))
                    if len(fields) == 4:
                        identities.add(_file_id(fields[2], fields[3]))
                    elif not _same_path(documents[-1], root_path):
                        # the file read has no known identity: it cannot be protected if it is moved
                        complete = False
                else:   # a document that may be a local file, at an unknown path
                    complete = False
                    LOGGER.warning("cannot locate the document %s of the imports closure", _unhex(fields[1]))
    except FileNotFoundError:
        return [], False, set(), None
    except (ValueError, IndexError):   # malformed: keep what was read, but it is not complete
        complete = False
    if end != records:
        complete = False
    return documents, complete, identities, root


def _same_path(path, root_path):
    if root_path is None:
        return False
    return os.path.normcase(os.path.abspath(path)) == os.path.normcase(os.path.abspath(root_path))


def _identity_now(path):
    """(st_dev, st_ino) of the file at path now, or None."""
    try:
        st = os.stat(path)
    except OSError:
        return None
    return st.st_dev, st.st_ino


def _file_id(dev, ino):
    """(st_dev, st_ino) as os.stat gives them, from Java's numbers (signed 64-bit)."""
    return int(dev) % (1 << 64), int(ino) % (1 << 64)


def resolve_input(path):
    """(resolved path, (st_dev, st_ino)) of an input file. The path as given must name an existing
    regular file (os.path.realpath alone is not strict: missing/../O.owl and O.owl/ would become
    O.owl); it is then resolved through the file system (symbolic links, then ..), and the
    resolved path must still name the same file. bytes and path-like objects are accepted.
    FileNotFoundError if not; ValueError if the name is not UTF-8 (which GemoTools refuses)."""
    path = os.fsdecode(os.fspath(path))
    try:
        st = os.stat(path)
    except OSError as e:
        raise FileNotFoundError(f"{path}: {e.strerror}") from None
    real = os.path.realpath(path)
    try:
        st_real = os.stat(real)
    except OSError as e:
        raise FileNotFoundError(f"{real}: {e.strerror}") from None
    if (st.st_dev, st.st_ino) != (st_real.st_dev, st_real.st_ino):
        raise FileNotFoundError(f"{path}: changed while it was resolved")
    if not stat.S_ISREG(st_real.st_mode):
        raise FileNotFoundError(f"{path}: not a regular file")
    try:
        os.fsencode(real).decode("utf-8")
    except UnicodeError:
        raise ValueError(f"{real!r}: the file name is not UTF-8, which the Java tools of GeMo need") from None
    return real, (st_real.st_dev, st_real.st_ino)


def _supplied_path(path):
    """The input path as supplied, made absolute without resolving anything (symbolic links and
    .. are left to the file system, as when the path itself is opened); ValueError if the name
    is not UTF-8 (which GemoTools refuses)."""
    path = os.fsdecode(os.fspath(path))
    if not os.path.isabs(path):
        path = os.path.join(os.getcwd(), path)
    try:
        os.fsencode(path).decode("utf-8")
    except UnicodeError:
        raise ValueError(f"{path!r}: the file name is not UTF-8, which the Java tools of GeMo need") from None
    return path


def _capture(path, identity, directory, name):
    """A copy, in the run's directory, of the input file path, read through one open descriptor
    whose file must be the one checked (identity): the run reads only the copy (GemoTools and
    the signature reader alike), so a replacement of the file during the run changes nothing,
    and the identity protected from the outputs is that of the file whose bytes were read."""
    # opened without waiting (O_NONBLOCK: a named pipe put in its place would block the open
    # until a writer comes; it is refused at once) and checked before anything is read
    fd = os.open(path, os.O_RDONLY | getattr(os, "O_NONBLOCK", 0) | getattr(os, "O_BINARY", 0)
                 | getattr(os, "O_CLOEXEC", 0))
    with open(fd, "rb") as f:
        st = os.fstat(f.fileno())
        if (st.st_dev, st.st_ino) != tuple(identity) or not stat.S_ISREG(st.st_mode):
            raise RuntimeError(f"the file {path} was replaced before it was read")
        data = f.read()
    copy = os.path.join(directory, name)
    with open(copy, "wb") as out:
        out.write(data)
    return copy


# the largest time limit (seconds, about 11.5 days): every wait of the run (poll, thread
# joins, subprocess) must be able to take it (larger ones overflowed, e.g. 1e308 in
# milliseconds); 0 means no limit
MAX_TIMEOUT = 1e6


def check_timeout(timeout):
    """The time limit in seconds as a float, or None for no limit (None or 0); ValueError unless
    it is a number from 0 to MAX_TIMEOUT (nan would never be reached)."""
    if timeout is None:
        return None
    try:
        value = float(timeout)
    except OverflowError:   # an int too large for a float
        value = math.inf
    except (TypeError, ValueError):
        raise ValueError(f"timeout must be a number of seconds, not {timeout!r}") from None
    if not math.isfinite(value) or not 0 <= value <= MAX_TIMEOUT:
        raise ValueError(f"timeout must be a number of seconds from 0 to {MAX_TIMEOUT:.0f} (0: no limit), "
                         f"not {timeout!r}")
    return value or None


_IRI_TOKEN = re.compile(r"<([^<>]*)>")


def _unescape(text, aliases):
    """Undo the renamings in GeMo's own output (gm*, gm): it has no literals or annotations
    and writes every name as <IRI>; the aliases occur nowhere in the input."""
    if text is None or not aliases:
        return text
    return _IRI_TOKEN.sub(lambda m: "<" + aliases[m.group(1)][1] + ">" if m.group(1) in aliases else m.group(0), text)


def _check_clause_names(h, snapshot):
    """The clauses must use only names of the snapshot, each with its type (a disagreement
    between the clause writer and reader would otherwise silently change the ontology)."""
    classes, roles = snapshot.internal_names()
    bad = [c for c in h.concepts2id if c not in classes] + [r for r in h.roles2id if r not in roles]
    if bad:
        raise RuntimeError("the clauses of the normaliser could not be read back: unexpected names "
                           + ", ".join(repr(x) for x in bad[:5]))


def compute_general_module(ontology_path, signature_path, *, deductive_module=True, general_module=False,
                           timeout=None, workspace=None, keep_workspace=False):
    """Run GeMo end to end and return a GeMoResult with the result ontologies as text."""
    from .pipeline import traversalH, GeMoTimeout
    from .deductive import deductive_module_axioms

    start = time.time()
    timeout = check_timeout(timeout)
    # resolve the paths once, through the file system, for the identity checks (os.path.abspath
    # is lexical and can name another file); GemoTools must then read exactly the ontology file
    # checked here (same identity). It reads it at the path as supplied, made absolute (symbolic
    # links and .. kept): the document IRI, against which the relative imports and IRIs of the
    # document are resolved (RDF/XML without xml:base), is that of the supplied path, as for any
    # other reader of the path (the oracle), not that of the file the links lead to, whose
    # directory may hold other imported documents (audit round 8)
    document_path = _supplied_path(ontology_path)
    ontology_path, ontology_id = resolve_input(ontology_path)
    signature_path, signature_id = resolve_input(signature_path)
    if workspace is not None:
        workspace = os.fsdecode(os.fspath(workspace))

    own_workspace = workspace is None
    result = GeMoResult(status="error", input_identities=[ontology_id, signature_id])
    run_dir = None
    children = ChildProcesses()
    previous = ChildProcesses.set_current(children)
    try:
        deadline = None if not timeout else start + timeout

        def timed(fn, *, read_only=False):
            return _with_deadline(fn, deadline, children, read_only=read_only)

        if own_workspace:
            run_dir = tempfile.mkdtemp(prefix="gemo-run-")
        else:
            # a private directory for this run: earlier runs, concurrent runs and the input
            # files in the supplied directory are never read or overwritten
            workspace = os.path.realpath(workspace)
            os.makedirs(workspace, exist_ok=True)
            run_dir = tempfile.mkdtemp(prefix="run-", dir=workspace)
        # the signature is read once, into the run directory, and only that copy is used
        signature_copy = _capture(signature_path, signature_id, run_dir, "input.sig")
        snapshot = take_snapshot(document_path, signature_copy, run_dir, timeout=remaining(deadline))
        # GemoTools could not take the identity of the file it read (Windows): it read the file
        # at the path; if that is not the file identified before, it may have read another one
        # (which, moved elsewhere afterwards, would not be protected: the list is not complete)
        replaced = snapshot.root is None and _identity_now(document_path) != ontology_id
        result.input_documents = sorted(set(snapshot.documents) | {ontology_path})
        result.input_documents_complete = snapshot.documents_complete and not replaced
        result.input_identities = sorted(set(result.input_identities) | snapshot.identities)
        if snapshot.root is not None and snapshot.root != ontology_id:
            raise RuntimeError(f"the ontology file {ontology_path} was replaced before it was read")
        if replaced:
            raise RuntimeError(f"the ontology file {ontology_path} was replaced while it was read")
        clauses = os.path.join(run_dir, "clauses.txt")
        normalise(snapshot.path, clauses, timeout=remaining(deadline))

        h = timed(lambda: traversalH(clauses))
        _check_clause_names(h, snapshot)
        h.workspace = os.path.join(run_dir, "hypergraph")
        h.deadline = deadline
        h.trace_deductive_module = deductive_module
        aliases = {typed_name: alias for alias, typed_name in snapshot.aliases.items()}
        result.ignored_signature_names = timed(lambda: h.load_signature(
            signature_copy, snapshot.classes, snapshot.roles, aliases), read_only=True)

        p_star = os.path.join(run_dir, "gmStar.owl")
        p_gm = os.path.join(run_dir, "gm.owl") if general_module else None
        stats = timed(lambda: h.main(path_gm_star=p_star, path_gm=p_gm))

        gm_star = _unescape(_read(p_star), snapshot.aliases)
        gm = _unescape(_read(p_gm), snapshot.aliases) if p_gm else None
        dm = None
        if deductive_module:
            dm, n_dm = timed(lambda: deductive_module_axioms(
                h, stats["deductive_module_clauses"], snapshot, run_dir, deadline))
            stats["dm"] = {"axioms": n_dm}
        if deadline is not None and time.time() > deadline:
            raise GeMoTimeout("time limit reached")
        result.stats.update(stats)
        result.gm_star, result.gm, result.deductive_module = gm_star, gm, dm
        result.status = "ok"
        return result
    except (GeMoTimeout, JavaTimeout) as e:
        result.status, result.message = "timeout", str(e) or "time limit reached"
        return result
    except JavaStackOverflow as e:
        result.status, result.message = "error", str(e)
        return result
    except Exception as e:  # reported to the caller in the result
        LOGGER.debug("GeMo failed", exc_info=True)
        result.status, result.message = "error", f"{type(e).__name__}: {e}"
        return result
    finally:
        # the whole clean-up with SIGTERM deferred (in the main thread): a SystemExit raised in it
        # would skip the rest; it is raised once the clean-up is complete
        with _Launching():
            try:
                # no Java process of this run may outlive it (time-out, SIGTERM, error)
                children.terminate()
                ChildProcesses.set_current(previous)
                if run_dir and not result.input_documents:
                    # stopped before the snapshot was read: the documents, if the snapshot got that far
                    # (without the exception for an unidentified root document: the file
                    # at its path was not checked after it was read, see above)
                    documents, complete, identities, _ = read_documents(run_dir)
                    if documents:
                        result.input_documents = sorted(set(documents) | {ontology_path})
                        result.input_documents_complete = complete
                        result.input_identities = sorted(set(result.input_identities) | identities)
                result.time_seconds = time.time() - start
            finally:
                if run_dir and not keep_workspace:
                    shutil.rmtree(run_dir, ignore_errors=True)
                elif run_dir:
                    result.workspace = run_dir


def _read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def _with_deadline(fn, deadline, children, *, read_only=False):
    """Stop at a computation boundary, never by injecting an exception into a thread.

    The timed worker checks for cancellation on entry to graph operations (also
    generator iterations in the resolution loops). Only call events, only in
    the worker: never interrupt subprocess creation, registration, I/O or
    cleanup. The caller stops the JVMs under the launch lock and waits for
    every writer before removing the workspace. A stalled signature reader
    can only read the private copy and set fields on a discarded graph.
    """
    from .pipeline import GeMoTimeout
    from .hypergraph_ont import Hypergraph_ont, ExprTable

    if deadline is None:
        return fn()
    if remaining(deadline) <= 0:
        raise GeMoTimeout("time limit reached")

    done = threading.Event()
    cancelled = False
    result, errors = [], []

    def checkpoint(frame, event, arg):
        # Returning None requests no per-line events. In particular, do not
        # raise in ChildProcesses or _Launching, even after the deadline.
        if cancelled:
            module = frame.f_globals.get("__name__")
            if module in ("gemo.pipeline", "gemo.resolution", "gemo.resolution_over_hypergraph",
                          "gemo.horn_encoding", "gemo.deductive") or (
                    module == "gemo.hypergraph_ont" and isinstance(frame.f_locals.get("self"),
                                                                  (Hypergraph_ont, ExprTable))):
                raise GeMoTimeout("time limit reached")

    def run():
        ChildProcesses.set_current(children)
        try:
            sys.settrace(checkpoint)
            result.append(fn())
        except BaseException as e:
            errors.append(e)
        finally:
            sys.settrace(None)
            done.set()

    worker = threading.Thread(target=run, daemon=True)
    try:
        with _Launching():
            worker.start()
        # An interrupted Thread.join can mark a still running thread stopped.
        # Wait on a separate event until SIGTERM is deferred for cleanup.
        if not done.wait(remaining(deadline)) or remaining(deadline) <= 0:
            raise GeMoTimeout("time limit reached")
    finally:
        with _Launching():
            if worker.ident is not None and not done.is_set():
                cancelled = True
                children.terminate()
                if not read_only:
                    worker.join()
    if errors:
        raise errors[0]
    return result[0]
