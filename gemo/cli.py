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
import collections
import errno
import io
import json
import logging
import math
import os
import signal
import stat
import sys
import threading
import time

from . import __version__
from .api import MAX_TIMEOUT, compute_general_module


def _destination(value):
    if value == "":
        raise argparse.ArgumentTypeError("must not be empty")
    return value


def _timeout(value):
    try:
        t = float(value)
    except ValueError:
        raise argparse.ArgumentTypeError(f"not a number: {value!r}") from None
    if not math.isfinite(t) or not 0 <= t <= MAX_TIMEOUT:
        raise argparse.ArgumentTypeError(f"must be a number of seconds from 0 to {MAX_TIMEOUT:.0f} (0: no limit), "
                                         f"not {value!r}")
    return t


class _Parser(argparse.ArgumentParser):
    """A usage error is not printed if the standard error is one of the input files named on
    the command line (2>>O.owl): the message would be appended to it."""

    argv = None   # the arguments parsed (default: sys.argv[1:])

    def error(self, message):
        if _stderr_is_an_input_argument(sys.argv[1:] if self.argv is None else self.argv):
            silence = getattr(sys.stderr, "silence", None)   # (the _Diagnostics of main)
            if silence is not None:
                silence()
            else:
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


# the help texts (not taken from __doc__, which python -OO removes)
_DESCRIPTION = """Computes the general module gm*_Sigma(O) of the ontology for the signature and writes it in OWL
functional syntax (default: ./gmStar.owl, '-' for standard output)."""
_EPILOG = """--timeout covers the whole run, including writing the results: a destination that cannot take
them in time (e.g. a named pipe without a reader) makes the run a time-out (exit code 3)."""


def build_parser():
    p = _Parser(prog="gemo", description=_DESCRIPTION, epilog=_EPILOG,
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
    whether several outputs may go to it (character devices: a terminal, /dev/null). A file
    other than a regular one without an identity (st_ino 0: Windows reports none for pipes)
    gets one equal to no other (two such pipes cannot be told apart; a regular file keeps its
    st_ino, whatever it is, so that it is never taken for a file other than an input)."""
    shareable = stat.S_ISCHR(st.st_mode)
    if not st.st_ino and not stat.S_ISREG(st.st_mode):
        return ("unidentified", object()), shareable
    return ("file", st.st_dev, st.st_ino), shareable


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
    """Identity of the standard error unless it is a character device (a terminal, /dev/null,
    which may take several outputs) or unavailable: a regular file (which an output or the
    diagnostics would corrupt, and which may be an input), or a pipe, FIFO or socket (which an
    output must not share with the diagnostics, e.g. --summary - with 2>&1); else None."""
    try:
        fd = sys.stderr.fileno()
        st = os.fstat(fd)
    except (AttributeError, OSError, ValueError, io.UnsupportedOperation):
        return None
    key, shareable = _key(st)
    return None if shareable else key


def _silence_fd(fd):
    """Point the descriptor fd to the null device (nothing more reaches the file it was)."""
    try:
        null = os.open(os.devnull, os.O_WRONLY)
        os.dup2(null, fd)
        os.close(null)
    except OSError:
        pass


class _Writer:
    """Writes to a descriptor that can block (a pipe, FIFO, terminal or socket) from a daemon
    thread, so that its callers never wait past a deadline (time.monotonic()): put() queues data
    (with wait: waiting, until the deadline, while more than limit bytes are queued; without: the
    data is refused at once if it does not fit), drain() waits until everything queued is
    written, close() ends the thread once nothing is left to write (and drops what is left once
    the deadline is reached or a write failed). The thread writes copies of at most CHUNK bytes,
    and begins none once the deadline is reached; a write in progress then (blocked on a pipe that
    nobody reads) is abandoned with its thread, which holds only that chunk: at most that chunk
    can still reach the reader after the deadline (a result cut short by the deadline is
    incomplete in any case, and the exit status says so). This also holds where select has no
    poll (Windows), and if another writer of the same pipe takes the space that a poll found."""

    CHUNK = 1 << 16

    def __init__(self, fd, deadline, limit=1 << 22):
        self.fd, self.deadline, self.limit = fd, deadline, limit
        self.queue, self.size = collections.deque(), 0
        self.error = None   # the OSError of a failed write
        self.expired = self.closed = False
        self.cond = threading.Condition()
        self.thread = threading.Thread(target=self._run, name="gemo-writer", daemon=True)
        self.thread.start()

    def _left(self):
        return self.deadline - time.monotonic()

    def put(self, data, wait=True):
        """False if the data cannot be queued (in time, or at once without wait), or an earlier
        write failed."""
        if not len(data):
            return not self._failed()
        with self.cond:
            while self.size and self.size + len(data) > self.limit and not self._failed():
                if not wait or self._left() <= 0:
                    return False
                self.cond.wait(min(self._left(), 1.0))
            if self._failed() or self.closed or self._left() <= 0:
                return False
            self.queue.append(memoryview(data))
            self.size += len(data)
            self.cond.notify_all()
            return True

    def drain(self):
        """True once everything queued is written; False if the deadline is reached first.
        OSError if a write failed."""
        with self.cond:
            while self.size and not self._failed() and self._left() > 0:
                self.cond.wait(min(self._left(), 1.0))
            if self.error is not None:
                raise self.error
            return not self.size

    def close(self):
        """No more data: the thread ends once the queue is empty; what is queued is dropped if
        the deadline is reached or a write failed (the thread then keeps no reference to it)."""
        with self.cond:
            self.closed = True
            if self._failed() or self._left() <= 0:
                self.queue.clear()
                self.size = 0
            self.cond.notify_all()
        if not self.size:
            self.thread.join(min(1.0, max(0.0, self._left())))

    def _failed(self):
        return self.error is not None or self.expired

    def _run(self):
        while True:
            with self.cond:
                while not self.queue and not self.closed:
                    self.cond.wait()
                if not self.queue:
                    return   # closed, everything written
                if self._left() <= 0:   # nothing is begun once the deadline is reached
                    self.expired = True
                    self.queue.clear()
                    self.size = 0
                    self.cond.notify_all()
                    return
                chunk = bytes(self.queue[0][:self.CHUNK])
            n = 0
            try:
                n = os.write(self.fd, chunk) or 0
            except BlockingIOError:   # a non-blocking descriptor that is full
                time.sleep(0.01)
            except OSError as e:
                with self.cond:
                    self.error = e
                    self.queue.clear()
                    self.size = 0
                    self.cond.notify_all()
                return
            chunk = None
            with self.cond:
                if n and self.queue:   # (close() may have dropped the queue meanwhile)
                    rest = self.queue[0][n:]
                    self.size -= n
                    if len(rest):
                        self.queue[0] = rest
                    else:
                        self.queue.popleft()
                    self.cond.notify_all()


class _Diagnostics:
    """The standard error of the command (sys.stderr and the handler of the "gemo" logger write
    here, see main).

    * If the standard error is a regular file, it might be a document of the input (2>>imported.owl),
      known only once the input is read: the diagnostics are held back from the start (before the
      arguments are parsed; in memory, then in a temporary file if they grow large, e.g. the trace
      of -v). confirm(): the file is known to be no document of the input, they are written.
      release(): the run ends without knowing (a usage error, a missing file, a time-out before
      the imports closure was read, a signal, an exception): they are written only if the file is
      empty (it was when the run started, and still is: 2>log holds nothing that they could
      corrupt), else they are dropped and the descriptor is pointed to the null device
      (silence()), so that nothing (not even a traceback) can reach a file that may be an input;
      restore() points it back (main: at the end of an in-process call).
    * deadline (time.monotonic(); before the arguments are parsed SUMMARY_GRACE seconds from the
      start, then the time limit plus SUMMARY_GRACE): a diagnostic for a standard error that can
      block (a pipe, terminal, socket) is written by a _Writer, and the run never waits for it:
      a diagnostic that does not fit into its queue (4 MiB) or that cannot be written by the
      deadline is dropped, with every later diagnostic. close() waits for the rest until the
      deadline (grace: at most that many seconds, e.g. after a signal). Without a deadline (no
      time limit) the writes block as usual.
    * A standard error that is not available (closed, sys.stderr None) takes nothing."""

    def __init__(self, stream):
        self.stream = stream
        self.deadline = None
        self.pending = None   # a temporary file while holding back
        self.dead = stream is None
        self.safe = False     # the standard error is known to be no document of the input
        self.writer, self.lock = None, threading.Lock()
        self.fd, self.regular, self.initially_empty = None, False, True
        self.saved = None     # a duplicate of the descriptor while it is silenced
        try:
            fd = stream.fileno()
            stream.flush()
            st = os.fstat(fd)
            self.fd, self.regular, self.initially_empty = fd, stat.S_ISREG(st.st_mode), st.st_size == 0
        except (AttributeError, OSError, ValueError, io.UnsupportedOperation):
            pass
        self.encoding = getattr(stream, "encoding", None) or "utf-8"
        if self.regular and not self.dead:
            import tempfile
            self.pending = tempfile.SpooledTemporaryFile(max_size=1 << 23)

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

    def set_deadline(self, deadline):
        with self.lock:
            self.deadline = deadline
            if self.writer is not None and deadline is not None:
                with self.writer.cond:
                    self.writer.deadline = deadline
                    self.writer.cond.notify_all()

    def confirm(self):
        """The standard error is no document of the input: write what was held back."""
        self.safe = True
        self.release()

    def _empty(self):
        try:
            return os.fstat(self.fd).st_size == 0
        except (OSError, TypeError):
            return False

    def release(self):
        """End of the holding back (see the class)."""
        pending, self.pending = self.pending, None
        if pending is None:
            return
        with pending:
            if not (self.safe or (self.initially_empty and self._empty())):
                self.silence()
                return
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
        if self.fd is not None and self.saved is None:
            try:
                self.saved = os.dup(self.fd)
            except OSError:
                pass
            _silence_fd(self.fd)

    def restore(self):
        """Point a silenced descriptor back to its file (nothing more is written to it here)."""
        saved, self.saved = self.saved, None
        if saved is not None:
            try:
                os.dup2(saved, self.fd)
            except OSError:
                pass
            os.close(saved)

    def close(self, grace=None):
        """At the end of the run: release(), then wait (until the deadline, or for at most grace
        seconds; not at all once diagnostics were dropped) for the writer, which then ends."""
        self.release()
        writer, dropped, self.dead = self.writer, self.dead, True
        if writer is None:
            return
        if dropped:
            grace = 0
        if grace is not None:
            with writer.cond:
                writer.deadline = min(writer.deadline, time.monotonic() + grace)
                writer.cond.notify_all()
        try:
            writer.drain()
        except OSError:
            pass
        writer.close()

    def _emit(self, text):
        if self.fd is None or self.deadline is None or self.regular:
            try:
                self.stream.write(text)
                self.stream.flush()
            except (AttributeError, OSError, ValueError):
                self.dead = True
            return
        with self.lock:   # (the worker threads of the run log too)
            if self.writer is None:
                self.writer = _Writer(self.fd, self.deadline)
        if not self.writer.put(text.encode(self.encoding, "backslashreplace"), wait=False):
            self.dead = True   # not writable in time, or the queue is full: drop this and every later diagnostic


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
    """The command line (argv: the arguments, default sys.argv[1:]); returns the exit status.
    For the run, sys.stderr is a _Diagnostics, and the "gemo" logger writes only to it (a handler
    of its own, not propagated: handlers of the root logger, e.g. of a hosting application, could
    write to a file that is an input); both are restored afterwards. In an in-process call (argv
    given) a silenced standard error descriptor is pointed back to its file at the end, unless an
    exception (other than SystemExit) propagates, whose traceback could reach that file; the
    command line (argv None) keeps it silenced until the process exits."""
    with _MAIN_LOCK:
        return _locked_main(argv)


# main() changes process-wide state for the run (sys.stderr, the "gemo" logger, the standard
# error descriptor) and restores it afterwards: overlapping calls (threads of a hosting
# application) would restore it in the wrong order, e.g. a call ending while another runs would
# let the other's diagnostics reach the host's handlers (audit round 8). They run one at a time.
_MAIN_LOCK = threading.Lock()


def _locked_main(argv):
    real_stderr = sys.stderr
    diag = _Diagnostics(real_stderr)   # (holds the diagnostics back from here on, see there)
    diag.set_deadline(time.monotonic() + SUMMARY_GRACE)   # until the arguments are parsed (a usage error)
    sys.stderr = diag
    logger = logging.getLogger("gemo")
    previous = logger.handlers[:], logger.propagate, logger.level
    handler = logging.StreamHandler(diag)
    handler.setFormatter(logging.Formatter("%(message)s"))
    for h in previous[0]:
        logger.removeHandler(h)
    logger.addHandler(handler)
    logger.propagate = False
    logger.setLevel(logging.WARNING)
    ended = None   # how the run ended: "return", "exit" (SystemExit) or None (another exception)
    try:
        status = _main(argv, diag)
        ended = "return"
        return status
    except SystemExit:
        ended = "exit"
        raise
    finally:
        # after a signal, a usage error or an exception: the diagnostics get at most one more second
        diag.close(None if ended == "return" else 1.0)
        if argv is not None and ended is not None:
            diag.restore()
        sys.stderr = real_stderr
        logger.removeHandler(handler)
        for h in previous[0]:
            logger.addHandler(h)
        logger.propagate = previous[1]
        logger.setLevel(previous[2])


def _main(argv, diag):
    parser = build_parser()
    parser.argv = argv
    args = parser.parse_args(argv)
    started = time.monotonic()
    deadline = None if not args.timeout else started + args.timeout
    diag.set_deadline(None if deadline is None else deadline + SUMMARY_GRACE)
    logging.getLogger("gemo").setLevel(logging.DEBUG if args.verbose else logging.WARNING)
    # the destinations that do not exist now: only a new file is ever created there (one that
    # another program creates meanwhile is not replaced, see _publish)
    absent = {d for _, d in _destinations(args) if _identity(d)[0][0] == "path"}
    inputs = [args.ontology, args.signature]
    # the identities that no output may have: input_keys (the input files, and once they are
    # read the documents of the imports closure as read), and err (the standard error)
    input_keys = {_input_identity(p) for p in inputs}   # the input files as they are now
    err = _stderr_identity()
    if err is not None and err in _protected(input_keys, inputs):
        # 2>>O.owl: no diagnostic may be appended to an input file
        diag.silence()
        if args.summary is not None:
            if not _write_summary(args.summary, {"status": "error",
                                                 "message": "the standard error is one of the input files"},
                                  input_keys | {err}, inputs, exclusive=True, deadline=_summary_deadline(deadline),
                                  absent=absent):
                return 1
        return 2
    keys = input_keys | ({err} if err is not None else set())
    dests = [d for _, d in _destinations(args)]
    ids = [key for key, shareable in map(_identity, dests) if not shareable]
    if len(ids) != len(set(ids)) or dests.count(STDOUT) > 1:
        parser.error("output, --deductive-module, --general-module and --summary must be different destinations")
    conflict = _input_conflict(args, input_keys, inputs)
    if conflict:
        parser.error("an output destination is one of the input files: " + " ".join(f"{n} {d}" for n, d in conflict))
    conflict = [(n, d) for n, d in _destinations(args) if err is not None and _identity(d)[0] == err]
    if conflict:
        parser.error("an output destination is the file of the standard error, where the diagnostics go: "
                     + " ".join(f"{n} {d}" for n, d in conflict))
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
        # the documents of the input are not known: the diagnostics held back are dropped
        # unless the standard error was empty (see _Diagnostics), an existing file is not
        # overwritten by the summary
        diag.release()
        message = f"file not found: {e}" if isinstance(e, FileNotFoundError) else str(e)
        print(f"gemo: {message}", file=sys.stderr)
        if args.summary is not None:
            _write_summary(args.summary, {"status": "error", "message": message},
                           keys, inputs, exclusive=True, deadline=_summary_deadline(deadline), absent=absent)
        return 1

    # the documents of the imports closure are known only now: never overwrite one of them. If
    # the list is incomplete (the run stopped before the input was read, or a document could
    # not be located), only new files, non-regular files and the standard output are written.
    # The input files are also protected by their identities when they were read (an input moved
    # in the meantime, e.g. onto an output path, is still refused).
    inputs = inputs + list(result.input_documents)
    input_keys |= {("file",) + tuple(i) for i in result.input_identities}
    keys |= input_keys
    exclusive = not result.input_documents_complete
    if err is not None and err in _protected(input_keys, inputs):
        # the standard error is a document of the input: the diagnostics are dropped
        diag.silence()
        result.status = "error"
        result.message = "the standard error is a document of the input (nothing written)"
        if args.summary is not None:
            _write_summary(args.summary, result.summary(), keys, inputs, exclusive, _summary_deadline(deadline),
                           absent=absent)
        return 1
    if exclusive:
        diag.release()   # not known to be no document of the input: see _Diagnostics
    else:
        diag.confirm()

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
            _write_summary(args.summary, result.summary(), keys, inputs, exclusive, _summary_deadline(deadline),
                           absent=absent)
        return 1

    written = []   # identities of the destinations opened for the results (also after a failure)
    if result.status == "ok":
        outputs = [("output", args.output, result.gm_star)]
        if args.deductive_module is not None:
            outputs.append(("--deductive-module", args.deductive_module, result.deductive_module))
        if args.general_module is not None:
            outputs.append(("--general-module", args.general_module, result.gm))
        try:
            _publish(outputs, keys, inputs, exclusive, deadline, written, absent)
        except (_Refused, _WriteTimeout, OSError, ValueError) as e:
            result.status = "timeout" if isinstance(e, _WriteTimeout) else "error"
            result.message = f"cannot write result: {e}"
            print(f"gemo: {result.status}: {result.message}", file=sys.stderr)
            if args.summary is not None and not _write_summary(args.summary, result.summary(), keys, inputs,
                                                               exclusive, _summary_deadline(deadline), written, absent):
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
        ok = _write_summary(args.summary, summary, keys, inputs, exclusive, _summary_deadline(deadline), written,
                            absent)

    if not ok:
        return 1
    return {"ok": 0, "timeout": 3}.get(result.status, 1)


def _write_summary(path, summary, keys, inputs, exclusive, deadline, written=(), absent=None):
    """Write the JSON summary; False (and a message) if it cannot be written."""
    try:
        _publish([("--summary", path, json.dumps(summary, indent=2) + "\n")], keys, inputs, exclusive, deadline,
                 list(written), absent)
        return True
    except (_Refused, _WriteTimeout, OSError, ValueError) as e:
        print(f"gemo: error: cannot write summary: {e}", file=sys.stderr)
        return False


def _publish(items, keys, inputs, exclusive, deadline, written=None, absent=None):
    """Write the texts of items [(option, destination, text)], UTF-8 encoded, in three steps.

    1. Every destination is opened and checked (a named pipe only checked, see step 2). One
       that did not exist when the run started
       (absent, a set of destinations; default: those that do not exist now) is always a new
       file: it is written to a new private file in the directory where it is to be created (see
       _open), to be published under its name in step 3 (which must be free now, and not be
       the name of another new file); so is one that has been removed since.
       Any other (a file, a named pipe, a device, the standard output) is opened without
       truncating it, and the open file is checked (so that a destination replaced after the
       checks of main, e.g. by a symbolic link to an input, is still refused): it must not be one
       of the input files (identities keys, or the current identities of the paths inputs), one
       of the files written (written) or opened here (the private files included), nor
       (exclusive) an existing regular file (for the standard output, which the shell has
       opened: a non-empty one).
    2. The private files are written, then the existing destinations (truncated, in place),
       the named pipes last, in their order: each is opened only now, checked again (it must
       still be the named pipe checked in step 1), written and closed before the next one is
       opened, so that a reader that reads them one after the other (cat a.pipe b.pipe) gets
       each result and its end (opening them all first would wait for a reader of the second
       while that reader waits for the end of the first: audit round 8).
    3. Only once everything is written, and before the deadline, the private files are
       published, each under its name only if that is still free (see _link_new): a file that
       another program has created there meanwhile is never replaced (that destination is then
       refused; the ones published before it stay, and are in written).
    So a failure or a time-out in steps 1 and 2 publishes no new file, and no file that the run
    did not create is removed (an existing destination may be left truncated or partly
    written). deadline (time.monotonic()): nothing is opened, truncated, written or published
    once it is reached, and opening a named pipe or writing to a pipe, terminal or socket stops
    when it is reached (_WriteTimeout). written (a list) gets the identity of every destination
    that holds (or may hold) a result of this call when it returns or fails: the existing ones
    opened, and the new ones published (not those discarded), so that the caller can protect
    them (e.g. from an error summary). Returns written."""
    if written is None:
        written = []
    if absent is None:
        absent = {dest for _, dest, _ in items if _identity(dest)[0][0] == "path"}
    protected = _protected(keys, inputs) | set(written)
    opened, new_names = [], set()   # _Destination; the names of the new files
    pipes = []   # (option, destination, data, identity) of the named pipes, written last (step 2)
    try:
        for name, dest, text in items:
            if dest != STDOUT and dest not in absent:
                try:
                    st = os.stat(dest)
                except OSError:
                    st = None
                if st is not None and stat.S_ISFIFO(st.st_mode):
                    key = _key(st)[0]
                    if key in protected:
                        raise _Refused(f"{name} {dest} is one of the input files or another output")
                    protected.add(key)
                    pipes.append((name, dest, text.encode("utf-8"), key))
                    continue
            d = _open(name, dest, exclusive, deadline, dest in absent)
            opened.append(d)
            if d.fd < 0:   # a replaced sys.stdout without a descriptor
                d.data = text
                continue
            d.data = text.encode("utf-8")
            st = os.fstat(d.fd)
            key, shareable = _key(st)
            d.regular = stat.S_ISREG(st.st_mode)
            if not shareable:
                d.key = key
            if d.temp is not None:
                # its name must be free now, and not be the name of another new file of this call
                target = os.path.normcase(os.path.abspath(d.target))
                if target in new_names:
                    raise _Refused(f"{name} {dest}: {d.target} is another output")
                if os.path.lexists(d.target):
                    raise _Refused(f"{name} {dest}: {d.target} was created by another program meanwhile; "
                                   "it is not overwritten")
                new_names.add(target)
            else:
                if key in protected:
                    raise _Refused(f"{name} {dest} is one of the input files or another output")
                if exclusive and d.regular and (d.own or st.st_size > 0):
                    raise _Refused(f"{name} {dest} exists" + ("" if d.own else " (a non-empty file)")
                                   + ", and not every document of the input is known (the run stopped before "
                                   "the input was read, or an imported document could not be located): "
                                   "it is not overwritten")
            if not shareable:
                protected.add(key)
                if d.temp is None:
                    written.append(key)   # (it may be truncated from here on)
        for d in sorted(opened, key=lambda d: d.temp is None):   # the private files first
            _check_deadline(deadline, f"before writing {d.name} {d.dest}")
            if d.own and d.regular and d.temp is None:
                os.ftruncate(d.fd, 0)
            try:
                _write_all(d.fd, d.data, d.regular, deadline)
            except _WriteTimeout:
                raise _WriteTimeout(f"time limit reached while writing {d.name} {d.dest}")
            except BaseException:
                if not d.own:
                    _silence_stdout(d.fd)
                raise
            if d.temp is not None:
                d.close()   # (before it is linked and its private name removed: Windows)
        for name, dest, data, key in pipes:
            d = _open(name, dest, exclusive, deadline)   # (waits for a reader, until the deadline)
            opened.append(d)
            st = os.fstat(d.fd)
            # (a pipe without an identity, see _key, can only be checked to be one)
            if d.temp is not None or not stat.S_ISFIFO(st.st_mode) or (key[0] == "file" and _key(st)[0] != key):
                raise _Refused(f"{name} {dest} was replaced meanwhile; nothing is written to it")
            written.append(key)
            _check_deadline(deadline, f"before writing {name} {dest}")
            try:
                _write_all(d.fd, data, False, deadline)
            except _WriteTimeout:
                raise _WriteTimeout(f"time limit reached while writing {name} {dest}")
            d.close()   # (its reader gets the end of this result before the next pipe is opened)
        _check_deadline(deadline, "before publishing the results")
        for d in opened:
            if d.temp is not None:
                written.append(_link_new(d))
    finally:
        for d in opened:
            d.close()
            if d.temp is not None:   # a private file not published
                _remove_private(d)
    return written


class _Destination:
    """An output opened by _open: descriptor fd (-1: a replaced sys.stdout without one), own (fd
    was opened here), temp (the private new file that fd is, to be published as target), key
    (its identity, unless shareable), data (what is written to it)."""

    def __init__(self, name, dest, fd, own, temp=None, target=None):
        self.name, self.dest, self.fd, self.own, self.temp, self.target = name, dest, fd, own, temp, target
        self.regular, self.key, self.data = False, None, None

    def close(self):
        if self.own and self.fd >= 0:
            fd, self.fd, self.own = self.fd, -1, False
            os.close(fd)


def _check_deadline(deadline, what):
    if deadline is not None and time.monotonic() >= deadline:
        raise _WriteTimeout(f"time limit reached {what}")


def _open(name, dest, exclusive, deadline, new=False):
    """The _Destination of an output, opened for writing without truncation: the standard
    output, an existing file (a named pipe without a reader is waited for until the deadline),
    or, if new (the destination did not exist when the run started) or if dest does not exist
    now, a new private file in the directory of the file to be created (see _new_file)."""
    _check_deadline(deadline, f"before opening {dest}")
    if dest == STDOUT:
        if sys.stdout is None:   # (its descriptor was closed when the interpreter started)
            raise OSError(errno.EBADF, "the standard output is closed")
        fd = _stdout_fd()
        try:
            sys.stdout.flush()
        except (OSError, ValueError):
            if fd is not None:
                _silence_stdout(fd)
            raise
        return _Destination(name, dest, fd if fd is not None else -1, False)
    flags = os.O_WRONLY | getattr(os, "O_BINARY", 0) | getattr(os, "O_CLOEXEC", 0)
    if deadline is not None:
        flags |= getattr(os, "O_NONBLOCK", 0)
    while not new:
        try:
            return _Destination(name, dest, os.open(dest, flags), True)
        except FileNotFoundError:
            break
        except OSError as e:
            if e.errno != errno.ENXIO or deadline is None:   # ENXIO: a named pipe without a reader
                raise
            if time.monotonic() >= deadline:
                raise _WriteTimeout(f"time limit reached while waiting for a reader of {dest}")
            time.sleep(min(0.05, max(0.0, deadline - time.monotonic())))
    directory, filename = _new_file(dest)
    import secrets
    while True:
        temp = os.path.join(directory, f".gemo-{secrets.token_hex(8)}.tmp")
        try:
            fd = os.open(temp, os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_BINARY", 0)
                         | getattr(os, "O_CLOEXEC", 0), 0o666)
            return _Destination(name, dest, fd, True, temp, os.path.join(directory, filename))
        except FileExistsError:
            continue
        except OSError as e:
            raise OSError(e.errno, e.strerror, dest) from None


def _new_file(dest):
    """(directory, file name) of the new file to create for the destination dest: dest itself,
    or for a (dangling) symbolic link the file that it names, through every link. The directory
    must exist as the file system resolves it (missing/../x.owl is refused, which
    os.path.realpath would turn into x.owl), and the file name must be one (not empty, as after
    a trailing slash, nor . or ..)."""
    path = dest
    for _ in range(40):
        try:
            link = os.readlink(path)
        except (OSError, ValueError):   # not a symbolic link, or not there
            break
        path = os.path.join(os.path.dirname(path), link)
    else:
        raise OSError(errno.ELOOP, os.strerror(errno.ELOOP), dest)
    directory, filename = os.path.split(path)
    directory = directory or os.curdir
    if filename in ("", os.curdir, os.pardir):
        raise _Refused(f"{dest} does not name a file")
    if not os.path.isdir(directory):
        raise OSError(errno.ENOENT, os.strerror(errno.ENOENT), dest)
    return directory, filename


def _remove_private(d):
    """Remove the private file of d, if its name still is that file."""
    try:
        if _key(os.lstat(d.temp))[0] == d.key:
            os.unlink(d.temp)
    except OSError:
        pass


def _link_new(d):
    """Publish the private file of d (completely written and closed) under the name d.target,
    which must still be free; returns the identity of the file published. The private file must
    still be the file written (_Refused if another program has replaced or removed it). A hard
    link never replaces a file (_Refused if one was created there meanwhile). If the hard link
    cannot be made (e.g. a FAT file system), the file is created under d.target, only if that
    name is free (O_EXCL), and written there (removed again if that fails)."""
    what = f"{d.name} {d.dest}"
    created = _Refused(f"{what}: {d.target} was created by another program meanwhile; it is not overwritten")
    try:
        mine = _key(os.lstat(d.temp))[0] == d.key
    except OSError:
        mine = False
    if not mine:
        raise _Refused(f"{what}: its private file {d.temp} was replaced or removed meanwhile; nothing is published")
    try:
        os.link(d.temp, d.target)
    except FileExistsError:
        raise created from None
    except (OSError, AttributeError, NotImplementedError):   # no hard link here
        try:
            fd = os.open(d.target, os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_BINARY", 0)
                         | getattr(os, "O_CLOEXEC", 0), 0o666)
        except FileExistsError:
            raise created from None
        key = None
        try:
            key = _key(os.fstat(fd))[0]
            _write_all(fd, d.data, True, None)
        except BaseException:
            os.close(fd)
            try:
                if key is not None and _key(os.lstat(d.target))[0] == key:
                    os.unlink(d.target)
            except OSError:
                pass
            raise
        os.close(fd)
        return key   # (the private file is removed by the caller)
    _remove_private(d)
    d.temp = None
    return d.key


def _write_all(fd, data, regular, deadline):
    """Write all of data to the descriptor (os.write may write less, or nothing if the descriptor
    is non-blocking and full). To a descriptor that can block (not a regular file) with a
    deadline: by a _Writer, so that no write keeps the run past the deadline."""
    if fd < 0:   # a replaced sys.stdout without a descriptor
        sys.stdout.write(data)
        sys.stdout.flush()
        return
    if deadline is not None and not regular:
        if time.monotonic() >= deadline:
            raise _WriteTimeout()
        writer = _Writer(fd, deadline, limit=len(data))
        try:
            if not writer.put(data) or not writer.drain():
                raise _WriteTimeout()
        finally:
            writer.close()
        return
    view, done = memoryview(data), 0
    while done < len(view):
        # nothing is written once the deadline is reached
        if deadline is not None and time.monotonic() >= deadline:
            raise _WriteTimeout()
        try:
            n = os.write(fd, view[done:done + (1 << 20)])
        except BlockingIOError:
            n = 0
        if not n:
            time.sleep(0.01)
            continue
        done += n


def _silence_stdout(fd):
    """After a failed write to the standard output: point it to the null device, so that the
    interpreter's final flush cannot fail again (and change the exit status to 120)."""
    try:
        null = os.open(os.devnull, os.O_WRONLY)
        os.dup2(null, fd)
        os.close(null)
    except OSError:
        pass
