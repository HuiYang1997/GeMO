"""Command line interface:  gemo ONTOLOGY SIGNATURE [options]

Computes the general module gm*_Sigma(O) of the ontology for the signature and writes it in OWL
functional syntax (default: ./gmStar.owl, '-' for standard output).

The signature file has the format of the original prototype: first line concept names, second
line role names (full IRIs, separated by spaces). Names on further lines are classified with the
ontology's signature (concept name if the ontology has such a class, else role name).

--timeout covers the whole run, including writing the results: a destination that cannot take
them in time (e.g. a named pipe without a reader) makes the run a time-out (exit code 3).
"""
import argparse
import errno
import io
import json
import logging
import math
import os
import signal
import stat
import sys
import time

from . import __version__
from .api import compute_general_module


def _destination(value):
    if value == "":
        raise argparse.ArgumentTypeError("must not be empty")
    return value


def _timeout(value):
    try:
        t = float(value)
    except ValueError:
        raise argparse.ArgumentTypeError(f"not a number: {value!r}") from None
    if not math.isfinite(t) or t < 0:
        raise argparse.ArgumentTypeError(f"must be a finite number of seconds >= 0 (0: no limit), not {value!r}")
    return t


class _Parser(argparse.ArgumentParser):
    """A usage error is not printed if the standard error is one of the input files named on
    the command line (2>>O.owl): the message would be appended to it."""

    argv = None   # the arguments parsed (default: sys.argv[1:])

    def error(self, message):
        if _stderr_is_an_input_argument(sys.argv[1:] if self.argv is None else self.argv):
            _silence_fd(2)
            self.exit(2)
        super().error(message)


_VALUE_OPTIONS = ("-o", "--output", "--deductive-module", "--general-module", "--summary", "--timeout",
                  "--keep-workspace")


def _stderr_is_an_input_argument(argv):
    """Whether the standard error is a regular file named by a positional argument (the
    ontology or signature; the arguments may not parse)."""
    err = _stderr_identity()
    if err is None:
        return False
    positional, skip, options = [], False, True
    for token in argv:
        if skip:
            skip = False
        elif options and token == "--":
            options = False
        elif options and token.startswith("-") and token != "-":
            skip = token in _VALUE_OPTIONS
        else:
            positional.append(token)
    for path in positional:
        try:
            if _key(os.stat(path))[0] == err:
                return True
        except (OSError, ValueError):
            pass
    return False


def build_parser():
    p = _Parser(prog="gemo", description=__doc__.split("\n\n")[1],
                                epilog=__doc__.split("\n\n")[3],
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("ontology", help="input ontology (OWL functional syntax, RDF/XML, ...; ALC part is used)")
    p.add_argument("signature", help="signature file (line 1: concept names, line 2: role names)")
    p.add_argument("-o", "--output", default="gmStar.owl", type=_destination,
                   help="where to write gm* (default: gmStar.owl; '-' = standard output)")
    p.add_argument("--deductive-module", metavar="FILE", type=_destination,
                   help="also compute the deductive module dm (a subset of the ontology) and write it here ('-' = standard output)")
    p.add_argument("--general-module", metavar="FILE", type=_destination,
                   help="also write gm, the general module before the optimisations Op1/Op2 (Theorem 4) ('-' = standard output)")
    p.add_argument("--summary", metavar="FILE", type=_destination,
                   help="write a JSON summary (status, sizes, time) here ('-' = standard output)")
    p.add_argument("--timeout", type=_timeout, default=None,
                   help="overall time limit in seconds (computation and writing the results)")
    p.add_argument("--keep-workspace", metavar="DIR", type=_destination,
                   help="keep the intermediate files, in a new subdirectory run-* of DIR")
    p.add_argument("-v", "--verbose", action="store_true", help="print the trace of the algorithm to stderr")
    p.add_argument("--version", action="version", version=f"GeMo {__version__}")
    return p


STDOUT = "-"   # the destination '-' (any of the four outputs) is the standard output


class _Refused(Exception):
    """A destination that must not be written (nothing was written to it)."""


class _WriteTimeout(Exception):
    """The time limit was reached while writing a destination."""


def _stdout_fd():
    """The descriptor of the standard output, or None (a replaced sys.stdout without one)."""
    try:
        return sys.stdout.fileno()
    except (AttributeError, OSError, ValueError, io.UnsupportedOperation):
        return None


def _key(st):
    """Identity of an open or existing file (hard and symbolic links to one file are equal), and
    whether several outputs may go to it (character devices: a terminal, /dev/null)."""
    return ("file", st.st_dev, st.st_ino), stat.S_ISCHR(st.st_mode)


def _identity(path):
    """(identity, shareable) of a destination: the file it refers to if it exists (for '-': the
    file open as standard output, so '-' and /dev/stdout are one destination, and '-' redirected
    to an input file is that file), else the resolved path."""
    if path == STDOUT:
        fd = _stdout_fd()
        try:
            return _key(os.fstat(fd)) if fd is not None else (("stdout",), False)
        except OSError:
            return ("stdout",), False
    try:
        return _key(os.stat(path))
    except OSError:
        return ("path", os.path.realpath(path)), False


def _input_identity(path):
    """Identity of an input path (a file name, also if it is '-'): the file it refers to if it
    exists, else the resolved path (the run then refuses the input)."""
    try:
        return _key(os.stat(path))[0]
    except OSError:
        return "path", os.path.realpath(path)


def _stderr_identity():
    """Identity of the standard error if it is a regular file (where the diagnostics go, which
    would corrupt an output or an input of the same file), else None."""
    try:
        fd = sys.stderr.fileno()
        st = os.fstat(fd)
    except (AttributeError, OSError, ValueError, io.UnsupportedOperation):
        return None
    return _key(st)[0] if stat.S_ISREG(st.st_mode) else None


def _silence_fd(fd):
    """Point the descriptor fd to the null device (nothing more reaches the file it was)."""
    try:
        null = os.open(os.devnull, os.O_WRONLY)
        os.dup2(null, fd)
        os.close(null)
    except OSError:
        pass


class _Diagnostics:
    """The standard error of the command (sys.stderr and the logging handler write here).

    * buffer_until_known(): if the standard error is a regular file, it might be a document of the input,
      known only once the input is read (2>>imported.owl): the diagnostics are kept (in memory,
      then in a temporary file if they grow large, e.g. the trace of -v) until release() (they
      are written then) or silence() (dropped, and the descriptor is pointed to the null
      device).
    * deadline (time.monotonic(), the time limit plus SUMMARY_GRACE): a diagnostic waits until
      the standard error can take it (a full pipe, a stopped terminal) at most until the
      deadline, and after it is written only as far as it can be without waiting; what cannot
      be written in time is dropped, and so is every later diagnostic. Without a deadline (no
      time limit) the writes block as usual."""

    def __init__(self, stream):
        self.stream = stream
        self.deadline = None
        self.pending = None   # a temporary text file while buffering
        self.dead = False
        try:
            self.fd = stream.fileno()
            stream.flush()
        except (AttributeError, OSError, ValueError, io.UnsupportedOperation):
            self.fd = None
        self.encoding = getattr(stream, "encoding", None) or "utf-8"

    def writable(self):
        return True

    def fileno(self):
        if self.fd is None:
            raise io.UnsupportedOperation("fileno")
        return self.fd

    def isatty(self):
        try:
            return self.stream.isatty()
        except (AttributeError, OSError, ValueError):
            return False

    def write(self, text):
        if not self.dead:
            if self.pending is not None:
                self.pending.write(text.encode("utf-8", "surrogatepass"))
            else:
                self._emit(text)
        return len(text)

    def flush(self):
        pass

    def buffer_until_known(self):
        if not self.dead and self.pending is None:
            import tempfile
            self.pending = tempfile.SpooledTemporaryFile(max_size=1 << 23)

    def release(self):
        pending, self.pending = self.pending, None
        if pending is not None:
            with pending:
                pending.seek(0)
                import codecs
                decoder = codecs.getincrementaldecoder("utf-8")("surrogatepass")
                for chunk in iter(lambda: pending.read(1 << 16), b""):
                    self.write(decoder.decode(chunk))
                self.write(decoder.decode(b"", final=True))

    def silence(self):
        if self.pending is not None:
            self.pending.close()
        self.pending, self.dead = None, True
        if self.fd is not None:
            _silence_fd(self.fd)

    def _emit(self, text):
        import select
        if self.fd is None or self.deadline is None or not hasattr(select, "poll"):
            try:
                self.stream.write(text)
                self.stream.flush()
            except (OSError, ValueError):
                self.dead = True
            return
        data = memoryview(text.encode(self.encoding, "backslashreplace"))
        poll = select.poll()
        poll.register(self.fd, select.POLLOUT)
        done = 0
        try:
            while done < len(data):
                left = self.deadline - time.monotonic()
                if not poll.poll(max(0, math.ceil(left * 1000))):
                    self.dead = True   # not writable in time: drop this and every later diagnostic
                    return
                try:   # at most PIPE_BUF bytes: a pipe that polls writable takes them without blocking
                    done += os.write(self.fd, data[done:done + getattr(select, "PIPE_BUF", 512)]) or 0
                except BlockingIOError:
                    pass
        except OSError:
            self.dead = True


def _destinations(args):
    return [(name, d) for name, d in (("output", args.output), ("--deductive-module", args.deductive_module),
                                      ("--general-module", args.general_module), ("--summary", args.summary))
            if d is not None]


def _protected(keys, inputs):
    """The identities that no destination may have: keys (identities of the inputs when they were
    read) and the current identities of the input paths."""
    return set(keys) | {_input_identity(p) for p in inputs}


def _input_conflict(args, keys, inputs):
    """The destinations (option name, path) that are one of the input files."""
    protected = _protected(keys, inputs)
    return [(name, d) for name, d in _destinations(args) if _identity(d)[0] in protected]


SUMMARY_GRACE = 5.0   # seconds after the time limit in which a summary (e.g. of the time-out) may be written


def _summary_deadline(deadline):
    return None if deadline is None else max(deadline, time.monotonic()) + SUMMARY_GRACE


def main(argv=None):
    real_stderr = sys.stderr
    diag = _Diagnostics(real_stderr)
    sys.stderr = diag
    try:
        return _main(argv, diag)
    finally:
        diag.release()
        sys.stderr = real_stderr
        for handler in logging.getLogger().handlers:   # (basicConfig of a run in this process)
            if getattr(handler, "stream", None) is diag:
                handler.setStream(real_stderr)


def _main(argv, diag):
    parser = build_parser()
    parser.argv = argv
    args = parser.parse_args(argv)
    started = time.monotonic()
    deadline = None if not args.timeout else started + args.timeout
    diag.deadline = None if deadline is None else deadline + SUMMARY_GRACE
    inputs = [args.ontology, args.signature]
    keys = {_input_identity(p) for p in inputs}   # the input files as they are now
    err = _stderr_identity()
    if err is not None and err in _protected(keys, inputs):
        # 2>>O.owl: no diagnostic may be appended to an input file
        diag.silence()
        if args.summary is not None:
            _write_summary(args.summary, {"status": "error", "message": "the standard error is one of the input files"},
                           keys | {err}, inputs, exclusive=True, deadline=_summary_deadline(deadline))
        return 2
    dests = [d for _, d in _destinations(args)]
    ids = [key for key, shareable in map(_identity, dests) if not shareable]
    if len(ids) != len(set(ids)) or dests.count(STDOUT) > 1:
        parser.error("output, --deductive-module, --general-module and --summary must be different destinations")
    conflict = _input_conflict(args, keys, inputs)
    if conflict:
        parser.error("an output destination is one of the input files: " + " ".join(f"{n} {d}" for n, d in conflict))
    conflict = [(n, d) for n, d in _destinations(args) if err is not None and _identity(d)[0] == err]
    if conflict:
        parser.error("an output destination is the file of the standard error, where the diagnostics go: "
                     + " ".join(f"{n} {d}" for n, d in conflict))
    if err is not None:
        keys.add(err)
        # it may be an imported document (known once the input is read): diagnostics wait
        diag.buffer_until_known()
    logging.basicConfig(stream=sys.stderr, level=logging.DEBUG if args.verbose else logging.WARNING,
                        format="%(message)s")
    # on SIGTERM (e.g. cancellation by the Protege plugin) exit through the normal clean-up,
    # which stops the Java processes of the run and removes the temporary workspace
    from .hypergraph_ont import sigterm_exit
    try:
        signal.signal(signal.SIGTERM, sigterm_exit)
    except (ValueError, OSError, AttributeError):  # not in the main thread / not supported
        pass

    try:
        result = compute_general_module(
            args.ontology, args.signature,
            deductive_module=args.deductive_module is not None,
            general_module=args.general_module is not None,
            timeout=args.timeout,
            workspace=args.keep_workspace,
            keep_workspace=args.keep_workspace is not None)
    except (FileNotFoundError, ValueError) as e:
        diag.release()
        message = f"file not found: {e}" if isinstance(e, FileNotFoundError) else str(e)
        print(f"gemo: {message}", file=sys.stderr)
        if args.summary is not None:
            # the documents of the input are not known: an existing file is not overwritten
            _write_summary(args.summary, {"status": "error", "message": message},
                           keys, inputs, exclusive=True, deadline=_summary_deadline(deadline))
        return 1

    # the documents of the imports closure are known only now: never overwrite one of them. If
    # the list is incomplete (the run stopped before the input was read, or a document could
    # not be located), only new files, non-regular files and the standard output are written.
    # The input files are also protected by their identities when they were read (an input moved
    # in the meantime, e.g. onto an output path, is still refused).
    inputs = inputs + list(result.input_documents)
    keys |= {("file",) + tuple(i) for i in result.input_identities}
    exclusive = not result.input_documents_complete
    if err is not None and err in _protected(keys - {err}, inputs):
        # the standard error is a document of the input: the diagnostics are dropped
        diag.silence()
        result.status = "error"
        result.message = "the standard error is a document of the input (nothing written)"
        if args.summary is not None:
            _write_summary(args.summary, result.summary(), keys, inputs, exclusive, _summary_deadline(deadline))
        return 1
    diag.release()

    if result.workspace:
        print(f"gemo: intermediate files kept in {result.workspace}", file=sys.stderr)
    if result.ignored_signature_names:
        print("gemo: warning: signature names that are not names of the ontology (line 1: concept names, "
              "line 2: role names) were ignored: " + " ".join(result.ignored_signature_names), file=sys.stderr)

    conflict = _input_conflict(args, keys, inputs)
    if conflict:
        result.status = "error"
        result.message = "an output destination is a document of the input (nothing written): " + \
            " ".join(f"{n} {d}" for n, d in conflict)
        print(f"gemo: error: {result.message}", file=sys.stderr)
        if args.summary is not None and ("--summary", args.summary) not in conflict:
            _write_summary(args.summary, result.summary(), keys, inputs, exclusive, _summary_deadline(deadline))
        return 1

    written = []   # identities of the destinations opened for the results (also after a failure)
    if result.status == "ok":
        outputs = [("output", args.output, result.gm_star)]
        if args.deductive_module is not None:
            outputs.append(("--deductive-module", args.deductive_module, result.deductive_module))
        if args.general_module is not None:
            outputs.append(("--general-module", args.general_module, result.gm))
        try:
            _publish(outputs, keys, inputs, exclusive, deadline, written)
        except (_Refused, _WriteTimeout, OSError, ValueError) as e:
            result.status = "timeout" if isinstance(e, _WriteTimeout) else "error"
            result.message = f"cannot write result: {e}"
            print(f"gemo: {result.status}: {result.message}", file=sys.stderr)
            if args.summary is not None and not _write_summary(args.summary, result.summary(), keys, inputs,
                                                               exclusive, _summary_deadline(deadline), written):
                return 1
            return 3 if result.status == "timeout" else 1
        gs = result.stats.get("gm_star", {})
        print(f"gemo: gm* written to {args.output if args.output != STDOUT else 'standard output'} "
              f"({gs.get('clauses')} axioms, length {gs.get('length')}) in {result.time_seconds:.2f}s",
              file=sys.stderr)
    else:
        print(f"gemo: {result.status}: {result.message}", file=sys.stderr)

    ok = True
    if args.summary is not None:
        summary = result.summary()
        if result.status == "ok":
            summary["outputs"] = {"gm_star": args.output, "deductive_module": args.deductive_module,
                                  "general_module": args.general_module}
        # the summary must not replace one of the results just written either
        ok = _write_summary(args.summary, summary, keys, inputs, exclusive, _summary_deadline(deadline), written)

    if not ok:
        return 1
    return {"ok": 0, "timeout": 3}.get(result.status, 1)


def _write_summary(path, summary, keys, inputs, exclusive, deadline, written=()):
    """Write the JSON summary; False (and a message) if it cannot be written."""
    try:
        _publish([("--summary", path, json.dumps(summary, indent=2) + "\n")], keys, inputs, exclusive, deadline,
                 list(written))
        return True
    except (_Refused, _WriteTimeout, OSError, ValueError) as e:
        print(f"gemo: error: cannot write summary: {e}", file=sys.stderr)
        return False


def _publish(items, keys, inputs, exclusive, deadline, written=None):
    """Write the texts of items [(option, destination, text)], UTF-8 encoded, as one step.

    Every destination is first opened without truncating it and the open file is checked (so
    that a destination replaced after the checks of main, e.g. by a symbolic link to an input,
    is still refused): it must not be one of the input files (identities keys, or the current
    identities of the paths inputs), one of the files written (written), nor (exclusive) an
    existing regular file (for the standard output, which the shell has opened: a non-empty
    one). Only then are the files truncated and written. deadline (time.monotonic()): nothing
    is opened, truncated or written once it is reached, and opening a named pipe or writing to
    a pipe, terminal or socket stops when it is reached (_WriteTimeout). If writing fails, the
    files created for this call and not completely written are removed. written (a list) gets
    the identity of every destination as soon as it is opened and checked, also if a later step
    fails, so that the caller can protect them (e.g. from an error summary). Returns written."""
    if written is None:
        written = []
    protected = _protected(keys, inputs) | set(written)
    opened = []   # [option, destination, fd, own, created, regular, key, text]
    try:
        for name, dest, text in items:
            fd, own, created = _open(dest, exclusive, deadline)
            opened.append([name, dest, fd, own, created, False, None, text])
            if fd < 0:   # a replaced sys.stdout without a descriptor
                continue
            st = os.fstat(fd)
            key, shareable = _key(st)
            regular = stat.S_ISREG(st.st_mode)
            opened[-1][5:7] = [regular, None if shareable else key]
            if key in protected:
                raise _Refused(f"{name} {dest} is one of the input files or another output")
            if exclusive and regular and not created and (own or st.st_size > 0):
                raise _Refused(f"{name} {dest} exists" + ("" if own else " (a non-empty file)")
                               + ", and not every document of the input is known (the run stopped before "
                               "the input was read, or an imported document could not be located): "
                               "it is not overwritten")
            if not shareable:
                protected.add(key)
                written.append(key)
    except BaseException:
        for name, dest, fd, own, created, regular, key, text in opened:
            if created:
                _remove_created(dest, fd)
            if own:
                os.close(fd)
        raise
    complete = set()   # indices of the destinations completely written
    try:
        for i, (name, dest, fd, own, created, regular, key, text) in enumerate(opened):
            _check_deadline(deadline, f"before writing {name} {dest}")
            if own and regular:
                os.ftruncate(fd, 0)
            try:
                _write_all(fd, text.encode("utf-8") if fd >= 0 else text, regular, deadline)
            except _WriteTimeout:
                raise _WriteTimeout(f"time limit reached while writing {name} {dest}")
            except BaseException:
                if not own:
                    _silence_stdout(fd)
                raise
            complete.add(i)
    except BaseException:
        # (time-out, write error, ...): the files created for this call that were not
        # completely written (still empty, or truncated) are not left behind as results
        for i, (name, dest, fd, own, created, regular, key, text) in enumerate(opened):
            if created and i not in complete:
                _remove_created(dest, fd)
        raise
    finally:
        for name, dest, fd, own, created, regular, key, text in opened:
            if own:
                os.close(fd)
    return written


def _check_deadline(deadline, what):
    if deadline is not None and time.monotonic() >= deadline:
        raise _WriteTimeout(f"time limit reached {what}")


def _open(dest, exclusive, deadline):
    """(descriptor, own, created) of a destination, opened for writing without truncation; -1
    for a replaced sys.stdout without a descriptor. A named pipe without a reader is waited for
    until the deadline."""
    _check_deadline(deadline, f"before opening {dest}")
    if dest == STDOUT:
        fd = _stdout_fd()
        try:
            sys.stdout.flush()
        except (OSError, ValueError):
            if fd is not None:
                _silence_stdout(fd)
            raise
        return (fd if fd is not None else -1), False, False
    flags = os.O_WRONLY | getattr(os, "O_BINARY", 0) | getattr(os, "O_CLOEXEC", 0)
    if deadline is not None:
        flags |= getattr(os, "O_NONBLOCK", 0)
    while True:
        try:
            try:
                return os.open(dest, flags | os.O_CREAT | os.O_EXCL, 0o666), True, True
            except FileExistsError:   # (or a symbolic link, possibly dangling)
                return os.open(dest, flags | os.O_CREAT, 0o666), True, False
        except OSError as e:
            if e.errno != errno.ENXIO or deadline is None:   # ENXIO: a named pipe without a reader
                raise
            if time.monotonic() >= deadline:
                raise _WriteTimeout(f"time limit reached while waiting for a reader of {dest}")
            time.sleep(min(0.05, max(0.0, deadline - time.monotonic())))


def _remove_created(path, fd):
    """Remove the file created for an output that is then not written, if path still names it."""
    try:
        if _key(os.stat(path))[0] == _key(os.fstat(fd))[0]:
            os.unlink(path)
    except OSError:
        pass


def _write_all(fd, data, regular, deadline):
    """Write all of data to the descriptor (os.write may write less, or nothing if the descriptor
    is non-blocking and full). For a non-regular file with a deadline, wait (poll) until it can
    take data and write at most PIPE_BUF bytes at a time, so that no write blocks past it."""
    if fd < 0:   # a replaced sys.stdout without a descriptor
        sys.stdout.write(data)
        sys.stdout.flush()
        return
    import select
    poll = select.poll() if hasattr(select, "poll") and not regular else None
    if poll is not None:
        poll.register(fd, select.POLLOUT)
    wait = poll is not None and deadline is not None
    view, done = memoryview(data), 0
    chunk = getattr(select, "PIPE_BUF", 512) if wait and not _non_blocking(fd) else 1 << 20
    while done < len(view):
        # nothing is written once the deadline is reached, also to a descriptor that is writable
        if deadline is not None and time.monotonic() >= deadline:
            raise _WriteTimeout()
        if wait:
            if not poll.poll(max(0, math.ceil((deadline - time.monotonic()) * 1000))):
                continue
            if time.monotonic() >= deadline:
                raise _WriteTimeout()
        try:
            n = os.write(fd, view[done:done + chunk])
        except BlockingIOError:
            n = 0
        if n is None or n == 0:
            if poll is None:
                time.sleep(0.01)
            elif not wait:
                poll.poll()
            continue
        done += n


def _non_blocking(fd):
    try:
        import fcntl
        return bool(fcntl.fcntl(fd, fcntl.F_GETFL) & os.O_NONBLOCK)
    except (ImportError, OSError, AttributeError):
        return False


def _silence_stdout(fd):
    """After a failed write to the standard output: point it to the null device, so that the
    interpreter's final flush cannot fail again (and change the exit status to 120)."""
    try:
        null = os.open(os.devnull, os.O_WRONLY)
        os.dup2(null, fd)
        os.close(null)
    except OSError:
        pass
