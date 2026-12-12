"""Command line interface:  gemo ONTOLOGY SIGNATURE [options]

Computes the general module gm*_Sigma(O) of the ontology for the signature and writes it in OWL
functional syntax (default: ./gmStar.owl, '-' for standard output).

The signature file has the format of the original prototype: first line concept names, second
line role names (full IRIs, separated by spaces). Names are also classified automatically, so a
file with one name per line works as well.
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
                   help="also compute the deductive module dm (a subset of the ontology) and write it here")
    p.add_argument("--general-module", metavar="FILE",
                   help="also write gm, the general module before the optimisations Op1/Op2 (Theorem 4)")
    p.add_argument("--summary", metavar="FILE", help="write a JSON summary (status, sizes, time) here")
    p.add_argument("--timeout", type=float, default=None, help="overall time limit in seconds")
    p.add_argument("--keep-workspace", metavar="DIR",
                   help="keep the intermediate files, in a new subdirectory run-* of DIR")
    p.add_argument("-v", "--verbose", action="store_true", help="print the trace of the algorithm to stderr")
    p.add_argument("--version", action="version", version=f"GeMo {__version__}")
    return p


def main(argv=None):
    parser = build_parser()
    args = parser.parse_args(argv)
    dests = [d for d in (args.output, args.deductive_module, args.general_module, args.summary) if d]
    files = [os.path.realpath(d) for d in dests if d != "-"]
    if len(files) != len(set(files)) or dests.count("-") > 1:
        parser.error("output, --deductive-module, --general-module and --summary must be different destinations")
    inputs = {os.path.realpath(args.ontology), os.path.realpath(args.signature)}
    if inputs & set(files):
        parser.error("an output destination is one of the input files")
    logging.basicConfig(stream=sys.stderr, level=logging.DEBUG if args.verbose else logging.WARNING,
                        format="%(message)s")
    # on SIGTERM (e.g. cancellation by the Protege plugin) exit through the normal clean-up,
    # which removes the temporary workspace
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
        print("gemo: warning: signature names not occurring in the ontology were ignored: "
              + " ".join(result.ignored_signature_names), file=sys.stderr)

    if result.status == "ok":
        try:
            _write(args.output, result.gm_star)
            if args.deductive_module:
                _write(args.deductive_module, result.deductive_module)
            if args.general_module:
                _write(args.general_module, result.gm)
        except OSError as e:
            result.status, result.message = "error", f"cannot write result: {e}"
            print(f"gemo: error: {result.message}", file=sys.stderr)
            if args.summary:
                _write_summary(args.summary, result.summary())
            return 1
        gs = result.stats.get("gm_star", {})
        print(f"gemo: gm* written to {args.output if args.output != '-' else 'standard output'} "
              f"({gs.get('clauses')} axioms, length {gs.get('length')}) in {result.time_seconds:.2f}s",
              file=sys.stderr)
    else:
        print(f"gemo: {result.status}: {result.message}", file=sys.stderr)

    if args.summary:
        summary = result.summary()
        if result.status == "ok":
            summary["outputs"] = {"gm_star": args.output, "deductive_module": args.deductive_module,
                                  "general_module": args.general_module}
            if result.deductive_module is not None:
                summary["dm"] = {"axioms": _count_axioms(result.deductive_module)}
        _write_summary(args.summary, summary)

    return {"ok": 0, "timeout": 3}.get(result.status, 1)


def _write_summary(path, summary):
    try:
        with open(path, "w", encoding="utf-8") as f:
            json.dump(summary, f, indent=2)
    except OSError as e:
        print(f"gemo: error: cannot write summary: {e}", file=sys.stderr)


def _count_axioms(doc):
    lines = doc.split("Ontology(", 1)[1].splitlines()
    return sum(1 for l in lines if l.strip() and l.strip() != ")")


def _write(path, text):
    if path == "-":
        sys.stdout.write(text)
    else:
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)
