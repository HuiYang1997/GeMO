"""Command line interface:  gemo ONTOLOGY SIGNATURE [options]

Computes the general module gm*_Sigma(O) of the ontology for the signature and writes it in OWL
functional syntax (default: ./gmStar.owl, '-' for standard output).

The signature file has the format of the original prototype: first line concept names, second
line role names (full IRIs, separated by spaces). Names on further lines are classified with the
ontology's signature (concept name if the ontology has such a class, else role name).
"""
import argparse
import json
import logging
import os
import signal
import sys

from . import __version__
from .api import compute_general_module


def build_parser():
    p = argparse.ArgumentParser(prog="gemo", description=__doc__.split("\n\n")[1],
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("ontology", help="input ontology (OWL functional syntax, RDF/XML, ...; ALC part is used)")
    p.add_argument("signature", help="signature file (line 1: concept names, line 2: role names)")
    p.add_argument("-o", "--output", default="gmStar.owl",
                   help="where to write gm* (default: gmStar.owl; '-' = standard output)")
    p.add_argument("--deductive-module", metavar="FILE",
                   help="also compute the deductive module dm (a subset of the ontology) and write it here ('-' = standard output)")
    p.add_argument("--general-module", metavar="FILE",
                   help="also write gm, the general module before the optimisations Op1/Op2 (Theorem 4) ('-' = standard output)")
    p.add_argument("--summary", metavar="FILE", help="write a JSON summary (status, sizes, time) here ('-' = standard output)")
    p.add_argument("--timeout", type=float, default=None, help="overall time limit in seconds")
    p.add_argument("--keep-workspace", metavar="DIR",
                   help="keep the intermediate files, in a new subdirectory run-* of DIR")
    p.add_argument("-v", "--verbose", action="store_true", help="print the trace of the algorithm to stderr")
    p.add_argument("--version", action="version", version=f"GeMo {__version__}")
    return p


STDOUT = "-"   # the destination '-' (any of the four outputs) is the standard output


def _identity(path):
    """What a destination or input path refers to: the file (device and inode, so that hard and
    symbolic links to one file are equal) if it exists, else the resolved path."""
    try:
        st = os.stat(path)
        return ("file", st.st_dev, st.st_ino)
    except OSError:
        return ("path", os.path.realpath(path))


def _destinations(args):
    return [(name, d) for name, d in (("output", args.output), ("--deductive-module", args.deductive_module),
                                      ("--general-module", args.general_module), ("--summary", args.summary)) if d]


def _input_conflict(args, inputs):
    """The destinations (option name, path) that are one of the input files."""
    protected = {_identity(p) for p in inputs}
    return [(name, d) for name, d in _destinations(args) if d != STDOUT and _identity(d) in protected]


def main(argv=None):
    parser = build_parser()
    args = parser.parse_args(argv)
    dests = [d for _, d in _destinations(args)]
    files = [_identity(d) for d in dests if d != STDOUT]
    if len(files) != len(set(files)) or dests.count(STDOUT) > 1:
        parser.error("output, --deductive-module, --general-module and --summary must be different destinations")
    conflict = _input_conflict(args, [args.ontology, args.signature])
    if conflict:
        parser.error("an output destination is one of the input files: " + " ".join(f"{n} {d}" for n, d in conflict))
    logging.basicConfig(stream=sys.stderr, level=logging.DEBUG if args.verbose else logging.WARNING,
                        format="%(message)s")
    # on SIGTERM (e.g. cancellation by the Protege plugin) exit through the normal clean-up,
    # which stops the Java processes of the run and removes the temporary workspace
    try:
        signal.signal(signal.SIGTERM, lambda signum, frame: sys.exit(128 + signum))
    except (ValueError, OSError, AttributeError):  # not in the main thread / not supported
        pass

    try:
        result = compute_general_module(
            args.ontology, args.signature,
            deductive_module=bool(args.deductive_module),
            general_module=bool(args.general_module),
            timeout=args.timeout,
            workspace=args.keep_workspace,
            keep_workspace=bool(args.keep_workspace))
    except FileNotFoundError as e:
        print(f"gemo: file not found: {e}", file=sys.stderr)
        if args.summary:
            _write_summary(args.summary, {"status": "error", "message": f"file not found: {e}"})
        return 1

    if result.workspace:
        print(f"gemo: intermediate files kept in {result.workspace}", file=sys.stderr)
    if result.ignored_signature_names:
        print("gemo: warning: signature names that are not names of the ontology (line 1: concept names, "
              "line 2: role names) were ignored: " + " ".join(result.ignored_signature_names), file=sys.stderr)

    # the documents of the imports closure are known only now: never overwrite one of them
    conflict = _input_conflict(args, [args.ontology, args.signature] + list(result.input_documents))
    if conflict:
        result.status = "error"
        result.message = "an output destination is a document of the input (nothing written): " + \
            " ".join(f"{n} {d}" for n, d in conflict)
        print(f"gemo: error: {result.message}", file=sys.stderr)
        if args.summary and ("--summary", args.summary) not in conflict:
            _write_summary(args.summary, result.summary())
        return 1

    ok = True
    if result.status == "ok":
        try:
            _write(args.output, result.gm_star)
            if args.deductive_module:
                _write(args.deductive_module, result.deductive_module)
            if args.general_module:
                _write(args.general_module, result.gm)
        except (OSError, ValueError) as e:
            result.status, result.message = "error", f"cannot write result: {e}"
            print(f"gemo: error: {result.message}", file=sys.stderr)
            if args.summary:
                _write_summary(args.summary, result.summary())
            return 1
        gs = result.stats.get("gm_star", {})
        print(f"gemo: gm* written to {args.output if args.output != STDOUT else 'standard output'} "
              f"({gs.get('clauses')} axioms, length {gs.get('length')}) in {result.time_seconds:.2f}s",
              file=sys.stderr)
    else:
        print(f"gemo: {result.status}: {result.message}", file=sys.stderr)

    if args.summary:
        summary = result.summary()
        if result.status == "ok":
            summary["outputs"] = {"gm_star": args.output, "deductive_module": args.deductive_module,
                                  "general_module": args.general_module}
        ok = _write_summary(args.summary, summary)

    if not ok:
        return 1
    return {"ok": 0, "timeout": 3}.get(result.status, 1)


def _write_summary(path, summary):
    """Write the JSON summary; False (and a message) if it cannot be written."""
    try:
        _write(path, json.dumps(summary, indent=2) + "\n")
        return True
    except (OSError, ValueError) as e:
        print(f"gemo: error: cannot write summary: {e}", file=sys.stderr)
        return False


def _write(path, text):
    """Write text, UTF-8 encoded, to the file path or, for '-', to the standard output."""
    data = text.encode("utf-8")
    if path == STDOUT:
        out = getattr(sys.stdout, "buffer", None)
        if out is None:   # a replaced sys.stdout without a byte stream
            sys.stdout.write(text)
            sys.stdout.flush()
            return
        sys.stdout.flush()
        out.write(data)
        out.flush()
    else:
        with open(path, "wb") as f:
            f.write(data)
