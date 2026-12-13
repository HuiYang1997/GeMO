import copy
import hashlib
from collections import deque

from halp.directed_hypergraph import DirectedHypergraph
from queue import Queue
from itertools import product
from .tools import log
import os
import re
import subprocess
import tempfile
import threading

# literals written by Ont2clauses.jar: "Er._D2" / "Ar._D2" (role restriction on a definer),
# "_D3" (definer), anything else is a concept name (IRI). '.' matches every character and \Z is
# the very end, exactly as in GemoTools.DEFINER_OR_ROLE_LITERAL (Java, matches() with DOTALL),
# which renames every class name that these patterns would match before the clausifier runs.
_ROLE_LITERAL = re.compile(r'^([EA])(.+)\.(_D[0-9]+)\Z', re.DOTALL)
_DEFINER = re.compile(r'^_D[0-9]+\Z')
_INTERNAL_DEFINER = re.compile(r'^D[0-9]+$')
OWL_THING = "http://www.w3.org/2002/07/owl#Thing"
OWL_NOTHING = "http://www.w3.org/2002/07/owl#Nothing"


_JAR_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "jars")
LOCALITY_JAR = os.path.join(_JAR_DIR, "locality-module.jar")
CLAUSES_JAR = os.path.join(_JAR_DIR, "Ont2clauses.jar")
JAVA = os.environ.get("GEMO_JAVA", "java")


_LAYOUT = " \t\r\n"


class JavaStackOverflow(RuntimeError):
    """Nesting beyond the stack of a bundled Java library."""


class JavaTimeout(Exception):
    """A bundled jar did not finish within the remaining time budget."""


def remaining(deadline):
    import time
    return None if deadline is None else deadline - time.time()


class _Launching:
    """Deferred termination while a child process is started and registered.

    The SIGTERM handler of the command line (sigterm_exit) raises SystemExit in the main thread,
    between any two bytecodes. Raised between the creation of a child process and its
    registration in ChildProcesses, it would leave a JVM that nobody stops. While the main thread
    is in this critical section the handler only records the signal; SystemExit is raised when
    the section ends, i.e. after the child is registered (and is then stopped by
    ChildProcesses.terminate). Other threads need no deferral: the handler never runs there,
    and terminate() waits (lock) for a launch in progress."""
    depth = 0          # nesting depth of the main thread in the critical section
    pending = None     # exit status of a deferred SIGTERM

    def __enter__(self):
        if threading.current_thread() is threading.main_thread():
            _Launching.depth += 1
        return self

    def __exit__(self, *exc):
        if threading.current_thread() is threading.main_thread():
            _Launching.depth -= 1
            if _Launching.depth == 0 and _Launching.pending is not None:
                status, _Launching.pending = _Launching.pending, None
                raise SystemExit(status)
        return False


def sigterm_exit(signum, frame):
    """SIGTERM handler of the command line: exit (status 128 + signum) through the normal
    clean-up, which stops the Java processes of the run and removes its workspace; deferred while
    the main thread starts a child process (see _Launching)."""
    if _Launching.depth > 0:
        _Launching.pending = 128 + signum
        return
    raise SystemExit(128 + signum)


def _popen(command):
    return subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            stdin=subprocess.PIPE if "GemoTools$Locality" in command else None)


class ChildProcesses:
    """The Java processes started for one GeMo run, by any thread.
    terminate() stops and reaps them and refuses new ones, so
    that a time-out or a signal (SIGTERM) never leaves a JVM running after the run's workspace
    is deleted. A process is created and registered under the lock (terminate() waits for a
    launch in progress) and, in the main thread, with SIGTERM deferred (_Launching)."""

    def __init__(self):
        self._procs = set()
        self._locality = None
        self._closed = False
        self._lock = threading.Lock()

    def start(self, command):
        with self._lock:
            if self._closed:
                raise JavaTimeout("the run was stopped")
            proc = _popen(command)
            self._procs.add(proc)
        return proc

    def discard(self, proc):
        with self._lock:
            self._procs.discard(proc)

    def locality(self, args):
        # One request at a time, always the same private paths. The deadline
        # owner calls terminate() even if we are blocked reading the reply.
        if self._locality is None:
            tools = os.path.join(_JAR_DIR, "gemo-tools.jar")
            args[1::2] = [os.fsencode(p).hex() for p in args[1::2]]
            with _Launching():
                self._locality = self.start([JAVA, "-Dfile.encoding=UTF-8", "-cp",
                                             os.pathsep.join([LOCALITY_JAR, tools]),
                                             "GemoTools$Locality"] + args)
        proc = self._locality
        proc.stdin.write(b"\n")
        proc.stdin.flush()
        tail = b""
        for line in proc.stdout:
            if line.rstrip() == b"GEMO_LOCALITY_DONE":
                return
            if b"java.lang.StackOverflowError" in line:
                raise JavaStackOverflow("ontology nested too deeply for locality-module.jar")
            tail = (tail + line)[-2000:]
        raise RuntimeError("locality module failed: " + tail.decode("utf-8", "replace"))

    def finish_locality(self):
        # EOF after the last reply lets the JVM exit normally. Keep it
        # registered until reaped so a timeout can still stop it meanwhile.
        proc = self._locality
        if proc is not None:
            output, _ = proc.communicate()
            if proc.returncode:
                raise RuntimeError("locality module failed: " + output[-2000:].decode("utf-8", "replace"))
            self.discard(proc)
            self._locality = None

    def terminate(self):
        with _Launching():   # a SIGTERM meanwhile is raised once all are stopped
            with self._lock:
                self._closed = True
                procs = list(self._procs)
            for proc in procs:
                _stop(proc)
            if self._locality is not None:
                try:
                    self._locality.stdin.close()
                except BrokenPipeError:  # stopped between write and flush
                    pass
                self._locality.stdout.close()

    # the processes of the run executing in the current thread (set by api._with_deadline
    # in the worker threads)
    _current = threading.local()

    @classmethod
    def current(cls):
        return getattr(cls._current, "group", None)

    @classmethod
    def set_current(cls, group):
        previous = cls.current()
        cls._current.group = group
        return previous


def _stop(proc):
    """Terminate and reap a child process, with SIGTERM deferred (see _Launching): a SystemExit
    raised while waiting for the child would leave it running, and no longer registered."""
    with _Launching():
        if proc.poll() is None:
            try:
                proc.terminate()
                proc.wait(timeout=2)
            except subprocess.TimeoutExpired:
                proc.kill()
            except OSError:
                pass
        try:
            proc.wait()
        except Exception:
            pass


def run_java(args, timeout=None):
    # run one of the bundled jars; raise an error if it fails (the prototype used
    # os.system and ignored failures)
    command = [JAVA, "-Dfile.encoding=UTF-8"] + (["-jar"] if args[0].endswith(".jar") else []) + list(args)
    if timeout is not None and timeout <= 0:
        raise JavaTimeout("time limit reached")
    group = ChildProcesses.current()
    proc = None
    try:
        with _Launching():   # a SIGTERM is raised after this block, with proc set (and registered)
            proc = group.start(command) if group is not None else _popen(command)
        output, _ = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        _stop(proc)
        raise JavaTimeout("time limit reached")
    except BaseException:
        # e.g. SystemExit raised by the SIGTERM handler
        if proc is not None:
            _stop(proc)
        raise
    finally:
        if proc is not None:
            if group is not None and proc.poll() is not None:   # else terminate() stops it
                group.discard(proc)
            if proc.stdout:
                proc.stdout.close()
    if proc.returncode != 0:
        if b"java.lang.StackOverflowError" in output or b"Ontology nested too deeply" in output:
            stage = args[3] if args[0] == "-cp" else os.path.basename(args[0])
            raise JavaStackOverflow(f"ontology nested too deeply for the bundled Java library ({stage})")
        tail = output.decode("utf-8", "replace")[-2000:]
        raise RuntimeError(f"command failed ({proc.returncode}): {' '.join(command)}\n{tail}")
    return subprocess.CompletedProcess(command, proc.returncode, output)


def _edge_order(e_id):
    # halp names hyperedges "e1", "e2", ...: write them in creation order
    return (len(e_id), e_id)


def _node_key(n):
    # run-independent sort key of a node (int, str or frozenset role literal)
    if isinstance(n, frozenset):
        return (2, 0, tuple(sorted(map(str, n))))
    if isinstance(n, int):
        return (0, n, ())
    return (1, 0, (str(n),))


def _tokenize(text):
    tokens, i = [], 0
    while i < len(text):
        c = text[i]
        if c.isspace():
            i += 1
        elif c in "()":
            tokens.append(c)
            i += 1
        elif c == "<":
            j = text.index(">", i)
            tokens.append(text[i:j + 1])
            i = j + 1
        else:
            j = i
            while j < len(text) and not text[j].isspace() and text[j] not in "()<":
                j += 1
            tokens.append(text[i:j])
            i = j
    return tokens


def canonical_axiom(text):
    # order-insensitive representation of an axiom in functional syntax: the operands of
    # ObjectUnionOf / ObjectIntersectionOf are sorted, so that the axiom written by the
    # locality-module jar can be matched with the one we wrote, whatever the operand order.
    # Keep the parentheses in a flat token key: hashing, comparing and sorting
    # nested tuples (even repr for the sort key) would themselves recurse.
    # By induction each child is canonical, so sorting just the commutative
    # operands identifies exactly the same pairs of axioms as before.
    stack = [[]]
    for token in _tokenize(text):
        if token == "(":
            stack.append([])
        elif token == ")":
            args = stack.pop()
            name = stack[-1].pop()[0]
            if name in ("ObjectUnionOf", "ObjectIntersectionOf", "EquivalentClasses", "DisjointClasses"):
                args.sort()
            # Reuse the largest child's deque to avoid copying a chain at every level.
            i = max(range(len(args)), key=lambda j: len(args[j]))
            key = args[i]
            for arg in reversed(args[:i]):
                key.extendleft(reversed(arg))
            key.extendleft(("(", name))
            for arg in args[i + 1:]:
                key.extend(arg)
            key.append(")")
            stack[-1].append(key)
        else:
            stack[-1].append(deque([token]))
    if len(stack) != 1 or len(stack[0]) != 1:
        raise ValueError("malformed locality axiom")
    return tuple(stack[0][0])


class Hypergraph_ont(DirectedHypergraph):
    def __init__(self):
        super().__init__()
        self.source_nodes = set([])

        self.add_node(-1)  # \perp
        self.add_node(0)  # \top

        self.D2QrD = {}
        self.D = set([])

        self.e2r = {}
        self.roles = set([])

        self.new_edge2pre_edges = {}
        self.new_edge2r = {}

        self.concepts2id = {}
        self.id2concept = {}
        self.concept_id = 1

        self.roles2id = {}
        self.id2role = {}

        self.sig_r = set([])
        self.sig_c = set([])
        self.current_r = set([])

        self.D2CD = LazyCD()  # D : (C_D, len(C_D)), C_D rendered on first use

        self.axiom2e_id = {}

        # directory for the files exchanged with the jars (created on first use)
        self.workspace = None

        # record the partial order of D (direct parents)
        # { D: {D1,...}}, D1 \prec D: D1 is a definer of the tail of a clause with Q r.D
        self.D_order = {}

    def get_concept_id(self, concept):
        # we assign each concept that is not a definer an id
        if _DEFINER.match(concept):
            return concept[1:]
        elif concept not in self.concepts2id:
            self.concepts2id[concept] = self.concept_id
            self.concept_id += 1

        return self.concepts2id[concept]

    def get_role_id(self, role):
        # roles are represented internally by ids "r1", "r2", ... so that role names
        # can never collide with the markers 'E', 'A' and definers 'D<n>' used in the
        # frozenset literals {Q, r, D}
        if role not in self.roles2id:
            r_id = f"r{len(self.roles2id) + 1}"
            self.roles2id[role] = r_id
            self.id2role[r_id] = role
        return self.roles2id[role]

    def role_name(self, r):
        return self.id2role.get(r, r)

    def concept_name(self, c):
        return self.id2concept.get(c, c)

    def load_one_line(self, line):
        # Transform a clause, e.g. "[+Er._D2, +Er._D4, -A1]", to a hyperedge (tail, head).
        # Returns None for empty lines.
        # strip only the ASCII layout of the clause format: IRIs may contain other
        # characters that str.strip() removes (e.g. U+00A0)
        body = line.strip(_LAYOUT)
        if not body:
            return None
        if body[0] != '[' or body[-1] != ']':
            raise ValueError(f"unexpected clause line: {line!r}")
        body = body[1:-1].strip(_LAYOUT)
        tail, head = set([]), set([])
        tautology = False
        for element in (body.split(", ") if body else []):
            element = element.strip(_LAYOUT)
            if element[0] == "-":
                flag_neg = True
            else:
                assert element[0] == "+", element
                flag_neg = False
            literal = element[1:]

            match_role = _ROLE_LITERAL.match(literal)
            if match_role and not _DEFINER.match(literal):
                if flag_neg:
                    raise ValueError(f"negative role restriction in clause {line!r}; class names "
                                     "of the form 'Er._D1' / 'Ar._D1' clash with the clausifier's role literals")
                Q, r_name, D = match_role.group(1), match_role.group(2), match_role.group(3)[1:]
                r = self.get_role_id(r_name)
                self.roles.add(r)
                head.add(frozenset([Q, r, D]))
            elif literal == OWL_THING:
                # +owl:Thing makes the clause a tautology, -owl:Thing is false
                tautology = tautology or not flag_neg
            elif literal == OWL_NOTHING:
                tautology = tautology or flag_neg
            else:
                c_id = self.get_concept_id(literal)
                if flag_neg:
                    tail.add(c_id)
                else:
                    head.add(c_id)

        if tautology:
            return set([0]), set([0])

        # in the case head is empty, let head = {-1}, where -1 represent \perp.
        if not head:
            head.add(-1)

        # in the case tail is empty, let tail = {0}, where 0 represent \top.
        if not tail:
            tail.add(0)

        return tail, head

    def update_D_order(self, tail, head):
        for n in tail:
            if isinstance(n, str) and n[0] == 'D':
                for n_next in head:
                    if isinstance(n_next, frozenset):
                        d_next = [e for e in n_next if e[0] == 'D'][0]
                        if d_next in self.D_order:
                            self.D_order[d_next].add(n)
                        else:
                            self.D_order[d_next] = {n}
        return

    def split_shared_definers(self, clauses):
        """The paper assumes that every definer D occurs in exactly one literal Q r.D. The
        clausifier reuses one definer for equal subconcepts (e.g. under a role in the
        signature and under one that is not), which breaks the selection of cl_Sigma(O).
        The occurrences of D are grouped by context: the literal Q r.D and the definers of
        the clause (its parent). The CNF clauses of one occurrence share this context and
        keep one definer; every further context gets a fresh definer D', and the clauses
        with not-D are copied for D'. Copies can create new shared definers (their own role
        literals), so this is repeated; it terminates because the definers are acyclic,
        which is checked first. clauses: list of [tail, head] (sets), changed in place."""
        # definer dependency D -> D' (a clause with not-D has a literal Q r.D')
        succ = {}
        for t, h in clauses:
            for d in t:
                if isinstance(d, str):
                    succ.setdefault(d, set()).update(self.get_concept(n) for n in h if isinstance(n, frozenset))
        state = {}
        for root in sorted(succ):
            if root in state:
                continue
            state[root] = 1
            stack = [(root, iter(sorted(succ.get(root, ()))))]
            while stack:
                d, it = stack[-1]
                nxt = next(it, None)
                if nxt is None:
                    state[d] = 2
                    stack.pop()
                elif state.get(nxt) == 1:
                    raise ValueError("cyclic definers in cl(O): class names such as '_D1' or 'Er._D1' "
                                     "clash with the definers of the clausifier")
                elif nxt not in state:
                    state[nxt] = 1
                    stack.append((nxt, iter(sorted(succ.get(nxt, ())))))

        numbers = [int(n[1:]) for t, h in clauses for n in t if isinstance(n, str)]
        numbers += [int(self.get_concept(n)[1:]) for t, h in clauses for n in h if isinstance(n, frozenset)]
        next_id = max(numbers, default=0) + 1

        # Indexed once and maintained (instead of rescanning all clauses in every pass):
        # groups: D -> {(literal Q r.D, parents): set of clause indices};
        # defs: D -> indices of the clauses with not-D (tails never change, clauses are only
        # appended). A pass processes the definers shared at its start, in the order of their
        # numbers, exactly as a rescan would; only definers whose groups gained a context
        # (children of the copied definitions) can be shared in the next pass.
        groups, defs = {}, {}

        def index_clause(i):
            tail, head = clauses[i]
            parents = frozenset(n for n in tail if isinstance(n, str))
            for d in parents:
                defs.setdefault(d, []).append(i)
            for n in head:
                if isinstance(n, frozenset):
                    D = self.get_concept(n)
                    groups.setdefault(D, {}).setdefault((n, parents), set()).add(i)
                    dirty.add(D)

        dirty = set()
        for i in range(len(clauses)):
            index_clause(i)
        while True:
            shared = {D: {k: set(v) for k, v in groups[D].items()} for D in dirty if len(groups[D]) > 1}
            dirty = set()
            if not shared:
                return clauses
            for D in sorted(shared, key=lambda d: int(d[1:])):
                definitions = [(set(clauses[i][0]), set(clauses[i][1])) for i in sorted(defs.get(D, ()))]
                keys = sorted(shared[D], key=lambda k: (sorted(map(str, k[0])), sorted(k[1])))
                for literal, parents in keys[1:]:
                    D_new = f"D{next_id}"
                    next_id += 1
                    _, r = self.get_role_and_definer(literal)
                    Q = 'E' if 'E' in literal else 'A'
                    new_literal = frozenset([Q, r, D_new])
                    for i in shared[D][(literal, parents)]:
                        clauses[i][1] = (clauses[i][1] - {literal}) | {new_literal}
                        group = groups[D][(literal, parents)]
                        group.discard(i)
                        if not group:
                            del groups[D][(literal, parents)]
                        groups.setdefault(D_new, {}).setdefault((new_literal, parents), set()).add(i)
                    for t, h in definitions:
                        clauses.append([(t - {D}) | {D_new}, set(h)])
                        index_clause(len(clauses) - 1)

    def load(self, file):
        # creat the hypergraph of ontology from clauses
        clauses = []
        with open(file, 'r', encoding='utf-8') as f:
            for line in f:
                parsed = self.load_one_line(line)
                if parsed is None:
                    continue
                tail, head = parsed
                if not tail & head:
                    # ignore tautology
                    clauses.append([set(tail), set(head)])

        for tail, head in self.split_shared_definers(clauses):
            if self.has_hyperedge(tail, head):
                continue
            self.add_hyperedge(tail, head)
            self.update_D_order(tail, head)
            # record the literals Qr.D only for clauses that are kept, otherwise
            # D2QrD refers to nodes that do not exist in the hypergraph
            for n in head:
                if isinstance(n, frozenset):
                    D = self.get_concept(n)
                    self.D2QrD.setdefault(D, set()).add(n)

        # D_order keeps the direct parents only (its one consumer,
        # traversalH.Rol_D_parents_all_not_in_Sig, propagates its flag along them)

        self.id2concept = {self.concepts2id[c]: c for c in self.concepts2id}
        return

    def get_concept(self, n):
        if isinstance(n, frozenset):
            for i in n:
                if i[0] == 'D':
                    return i
        else:
            return n

    def get_role(self, n):
        if isinstance(n, frozenset):
            for i in n:
                if i[0] not in {"D", "E", "A"}:
                    return i

    def get_role_and_definer(self, n):
        D, r = None, None
        if isinstance(n, frozenset):
            for i in n:
                if i[0] == 'D':
                    D = i
                elif i[0] not in {'E', 'A'}:
                    r = i

        return D, r

    def get_role_and_concept(self, head):
        set_role, set_concept = set([]), set([])
        for n in head:
            if isinstance(n, frozenset):
                for i in n:
                    if i[0] == 'D':
                        set_concept.add(i)
                    elif i[0] not in {'E', 'A'}:
                        set_role.add(i)
            else:
                set_concept.add(n)
        return set_role, set_concept

    def traverse_backward(self, source_nodes, avaliable_edges=None, flag_bottom=True):
        # Pe consist of tracked hyperedges id
        Pe = set([])
        # Explicitly tracks the set of visited nodes
        visited_nodes = set([])

        Q = Queue()
        for n in source_nodes:
            assert self.has_node(n)
            Q.put(n)

        # By default, \perp is in signature
        if self.has_node(-1) and flag_bottom:
            Q.put(-1)

        # traverse all hyperedge and r-edge
        while not Q.empty():
            current_node = Q.get()
            visited_nodes.add(current_node)
            for hyperedge_id in self.get_backward_star(current_node):
                if avaliable_edges and hyperedge_id not in avaliable_edges:
                    continue

                if hyperedge_id in Pe:
                    continue
                else:
                    tail_nodes = self.get_hyperedge_tail(hyperedge_id)
                    head_nodes = set(self.get_hyperedge_head(hyperedge_id))
                    # _, head_nodes_concept = self.get_role_and_concept(head_nodes)
                    if head_nodes.issubset(visited_nodes):
                        Pe.add(hyperedge_id)

                        # Traversing a hyperedge in current_node's forward star yields
                        # the set of head nodes of the hyperedge; visit each head node
                        for n in tail_nodes:
                            if n not in visited_nodes:
                                if isinstance(n, str):
                                    # a definer whose literal Qr.D only occurred in a dropped
                                    # tautology has no entry in D2QrD (nothing to visit)
                                    for QrD in self.D2QrD.get(n, ()):
                                        Q.put(QrD)
                                else:
                                    Q.put(n)

        return Pe

    def traverse_forward(self, source_nodes, avaliable_edges=None, flag_top=True, sig_r=None):
        # Pe consist of tracked hyperedges id
        # if sig_r is None:
        #     sig_r = self.roles

        Pe = set([])
        # Explicitly tracks the set of visited nodes
        visited_nodes_no_D = set([])

        Q = Queue()
        for n in source_nodes:
            if self.has_node(n):
                Q.put(n)

        if self.has_node(0) and flag_top:
            Q.put(0)

        # traverse all hyperedge and r-edge
        while not Q.empty():
            current_node = Q.get()
            visited_nodes_no_D.add(current_node)
            for hyperedge_id in self.get_forward_star(current_node):
                if avaliable_edges and hyperedge_id not in avaliable_edges:
                    continue

                if hyperedge_id not in Pe:
                    head_nodes = self.get_hyperedge_head(hyperedge_id)
                    tail_nodes = set(self.get_hyperedge_tail(hyperedge_id))
                    # log(head_nodes, tail_nodes)

                    if tail_nodes.issubset(visited_nodes_no_D):
                        # log('add')
                        for n_h in head_nodes:
                            if isinstance(n_h, frozenset):
                                if sig_r != None and self.get_role(n_h) not in sig_r and 'A' in n_h:
                                    break
                        else:
                            Pe.add(hyperedge_id)

                            # Traversing a hyperedge in current_node's forward star yields
                            # the set of head nodes of the hyperedge; visit each head node
                            for n in head_nodes:
                                A_n = self.get_concept(n)
                                if A_n not in visited_nodes_no_D:
                                    assert A_n == n or A_n[0] == 'D'
                                    if self.has_node(A_n):
                                        Q.put(A_n)
                                r_n = self.get_role(n)
                                if r_n and sig_r != None:
                                    sig_r.add(r_n)

        return Pe

    def axioms2tuple(self, axiom):
        return axiom
        # str_ofaxiom = axiom.replace('(', '').replace(')', '').replace("ObjectUnionOf", "|").replace('SubClassOf', '') \
        #     .replace("ObjectAllValuesFrom", "-A").replace("ObjectSomeValuesFrom", "-E") \
        #     .replace('ObjectIntersectionOf', "").replace(" ", "")
        # L = str_ofaxiom.split("|")
        # L_left, L_right = L[0][1:-1].replace("><", "-"), L[-1]
        # if len(L_left) == 2:
        #     L_right_1 = L_right.split('-')
        #     L_right_2 = []
        #     for n in L_right_1:
        #         if n[0] == 'E' or n[0] == 'A':
        #             L_right_2.append(n)
        #         else:
        #             L_right_2 += n.replace('><', "> <").split(' ')
        #     result = tuple([
        #         frozenset(L_left.split('-')),
        #         frozenset(L_right_2)
        #     ])
        # else:
        #     result = frozenset(L_left.split('-'))
        #
        # log(axiom, result)
        # return result

    def render_concept(self, n, type):
        """One node of a hyperedge as a concept in OWL functional syntax, as it is in the graph
        (definers written as the names <D1>, ...): type 'idForm' (concept names and roles written
        as their internal ids) or 'originalForm' (their IRIs). Written structurally: an IRI is
        never re-read, so names containing spaces, parentheses or constructor words stay intact.
        The 'gmStar' form (definers replaced by C_D) is written from expressions (edges2axiom)."""
        if n == 0:
            return 'owl:Thing'
        if n == -1:
            return 'owl:Nothing'
        if isinstance(n, int):
            return f'<{n}>' if type == 'idForm' else f'<{self.id2concept[n]}>'
        if isinstance(n, frozenset):
            D, r = self.get_role_and_definer(n)
            role = r if type == 'idForm' else self.role_name(r)
            quantifier = 'ObjectSomeValuesFrom' if 'E' in n else 'ObjectAllValuesFrom'
            return f"{quantifier}(<{role}> <{D}>)"
        assert isinstance(n, str)
        if _INTERNAL_DEFINER.match(n):
            return f"<{n}>"
        # concept built by D-Prop / conD-Elim
        return self.D2CD.exprs.ofn(self.node_expr(n))

    def edges2axiom(self, e_id, type):
        """The axiom (OWL functional syntax) of the hyperedge e_id. 'gmStar': definers replaced
        by C_D, written from the expressions of output_key (so equal operands are written once
        and getLength counts exactly what is written); 'idForm' / 'originalForm': the clause as
        it is in the graph (render_concept)."""
        if type == 'gmStar':
            E = self.D2CD.exprs
            lhs, rhs = self.output_key(e_id)
            return f"SubClassOf({E.ofn(lhs)} {E.ofn(rhs)})"
        tail = set(self.get_hyperedge_tail(e_id))
        if len(tail) > 1:
            tail.discard(0)
        tail_list = sorted(self.render_concept(n, type) for n in tail)
        assert tail_list
        left_C = tail_list[0] if len(tail_list) == 1 else f"ObjectIntersectionOf({' '.join(tail_list)})"

        # \bot is neutral for disjunctions
        head = set(self.get_hyperedge_head(e_id))
        if len(head) > 1:
            head.discard(-1)
        rank = lambda n: (2 if 'A' in n else 1) if isinstance(n, frozenset) else 0
        right_C_list = [c for _, c in sorted((rank(n), self.render_concept(n, type)) for n in head)]
        if len(right_C_list) == 0:
            right_C = "owl:Nothing"
        elif len(right_C_list) == 1:
            right_C = right_C_list[0]
        else:
            right_C = f"ObjectUnionOf({' '.join(right_C_list)})"
        return f"SubClassOf({left_C} {right_C})"

    def concept_node(self, expr):
        """Graph node (a head literal) for a concept built by D-Prop, given as an expression id
        of self.D2CD.exprs: the token '$<id>' (owl:Thing for top). The expression stays a
        hash-consed DAG; it is rendered only if it is written (edges2axiom), so a propagated
        filler that is shared, or deleted by a later simplification, is never expanded into a
        string. Equal expressions give equal tokens. The table is shared by all copies of the
        graph of a run (LazyCD.__deepcopy__)."""
        if expr == self.D2CD.exprs.TOP:
            return 'owl:Thing'
        return f"${expr}"

    def node_expr(self, n):
        # the concept of a node of a hyperedge, as written in 'gmStar' form (definers replaced
        # by C_D), as an id of self.D2CD.exprs; a concept built by D-Prop is a token
        # (concept_node), one built by conD-Elim a string in the lisp-like syntax
        E = self.D2CD.exprs
        if n == 0:
            return E.TOP
        if n == -1:
            return E.BOT
        if isinstance(n, int):
            return E.name(f'<{self.id2concept[n]}>')
        if isinstance(n, frozenset):
            D, r = self.get_role_and_definer(n)
            return E.quant('some' if 'E' in n else 'all', self.role_name(r), self.D2CD.expr[D])
        if n in self.D2CD.expr and _INTERNAL_DEFINER.match(n):
            return self.D2CD.expr[n]
        if n[0] == '$':
            return int(n[1:])   # concept_node
        if n[0] in "(<" or n.startswith('owl:'):
            # a concept written in the lisp-like syntax (conD-Elim)
            return E.parse(n)
        return E.name(f"<{n}>")

    def output_key(self, e_id):
        """Key of the axiom written for the hyperedge e_id in 'gmStar' form: (conjunction of
        the tail, disjunction of the head) as expression ids. Hyperedges with equal keys are
        written as the same axiom (up to the order and nesting of operands), e.g. clauses of two
        definers with equal C_D."""
        E = self.D2CD.exprs
        # (nodes in a run-independent order: new expressions get their ids in this order)
        return (E.conj([self.node_expr(n) for n in sorted(self.get_hyperedge_tail(e_id), key=_node_key)]),
                E.disj([self.node_expr(n) for n in sorted(self.get_hyperedge_head(e_id), key=_node_key)]))

    def output_edges(self, edges=None):
        """The hyperedges (default: all) that make up the ontology written by
        hypergraph2ont(..., 'gmStar'), in writing order: of the hyperedges that become the same
        axiom once the definers are replaced by C_D, only the shortest one (the first one if
        several are equally short). Only the output is de-duplicated: the hyperedges and their
        provenance for dm are kept."""
        if edges is None:
            edges = self.get_hyperedge_id_set()
        E = self.D2CD.exprs
        best = {}
        for e_id in sorted(edges, key=_edge_order):
            key = self.output_key(e_id)
            if E.is_tautology(*key):
                # e.g. X SubClassOf X, from a clause not D u X with D replaced by C_D = X u ...
                continue
            length = self.getedgelength(e_id)
            if key not in best or length < best[key][0]:
                best[key] = (length, e_id)
        # Theorem 4 deletes the clauses subsumed by others; merging restrictions (output_key)
        # can expose a subsumption that the clauses do not show, e.g. A <= E r.(P u Q) and
        # A <= E r.P u E r.Q u E s.B (heads {E r.D1} and {E r.D2, E r.D3, E s.D4}). An axiom
        # L <= R whose conjuncts of L and disjuncts of R are among those of another axiom
        # L' <= R' entails it, which is dropped (the stronger one is written). The operands are
        # compared with the merged restrictions split again into paths (ExprTable._paths, audit
        # rounds 5 and 6): R is the disjunction of its existential paths E r_1. ... E r_k. a
        # (E r.(C_1 u ... u C_m) = E r.C_1 u ... u E r.C_m, down chains of restrictions), L the
        # conjunction of its universal paths (dually, exact), so that A <= E r.(P u Q) is seen to
        # entail A <= E r.(P u Q u B), the merge of E r.P u E r.(Q u B), and
        # A <= E r.E s.(P u Q) to entail A <= E r.E s.(P u Q u B). A restriction with too many
        # paths is split one level only (_paths), and two splits of different depth are not
        # comparable (audit round 7: E r.E s.P, path (rs, P), does not show that it entails
        # E r.(E s.P u Z) split one level, (r, E s.P)), so the axioms are compared twice: first
        # with every restriction split one level (as in audit round 5), then, among the axioms
        # left, with the paths. Each comparison is exact and drops only axioms entailed by one
        # that it keeps, so the result entails every axiom; an axiom dropped by the comparison
        # of one level (round 5) is never written
        order = lambda key: (E.digest[key[0]], E.digest[key[1]])
        keep = list(best)
        for deep in (False, True):
            signed = {}
            for key in keep:
                lhs, rhs = key
                signed[key] = frozenset([(0,) + p for p in E.side_paths(lhs, 'all', deep)]
                                        + [(1,) + p for p in E.side_paths(rhs, 'some', deep)])
            keep = minimal_sets(signed, order)
        # write in an order independent of hyperedge creation (which follows set iteration)
        return [best[key][1] for key in sorted(keep, key=order)]

    def hypergraph2ont(self, path_ont=None, type='idForm'):
        if not path_ont:
            path_ont = self.workspace_path("current_ont.owl")

        if type == 'idForm':
            self.axiom2e_id = {}
        with open(path_ont, 'w', encoding='utf-8') as f:
            f.write("Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n"
                    "Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n"
                    "Prefix(xml:=<http://www.w3.org/XML/1998/namespace>)\n"
                    "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n"
                    "Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n"
                    "\nOntology(\n")
            if type == 'gmStar':
                edges = self.output_edges()
            else:
                edges = sorted(self.get_hyperedge_id_set(), key=_edge_order)
            for e_id in edges:
                axiom_e = self.edges2axiom(e_id, type)
                if type == 'idForm':
                    self.axiom2e_id[canonical_axiom(axiom_e)] = e_id
                f.write(axiom_e + '\n')
            f.write(')\n')
        return

    def workspace_path(self, name):
        # every run works in its own directory (the prototype used fixed relative paths
        # such as locality_module/current_ont.owl, shared by all runs)
        if self.workspace is None:
            self.workspace = tempfile.mkdtemp(prefix="gemo-")
        os.makedirs(self.workspace, exist_ok=True)
        return os.path.join(self.workspace, name)

    def star_module(self, sig_r, sig_c):
        # locality-based star module of the hypergraph (written in 'idForm') for the
        # signature sig_c (concept ids / definers) and sig_r (role ids)
        path_ont = self.workspace_path("current_ont.owl")
        path_module = self.workspace_path("module")
        path_sig = self.workspace_path("sig")

        if not self.axiom2e_id or not os.path.exists(path_ont):
            self.hypergraph2ont(path_ont)

        # write signature
        with open(path_sig, 'w', encoding='utf-8') as f1:
            f1.write("concepts [\n")
            for c in sorted(str(c) for c in sig_c):
                f1.write(c + '\n')
            f1.write("]\nroles [\n")
            for r in sorted(sig_r):
                f1.write("" + r + '\n')
            f1.write(']')

        if os.path.exists(path_module):
            os.remove(path_module)
        args = ["--ontology", path_ont, "--sig", path_sig, "--output", path_module]
        group = ChildProcesses.current()
        if group is None:
            run_java([LOCALITY_JAR] + args, timeout=remaining(getattr(self, "deadline", None)))
        else:
            group.locality(args)

        # load_locality_module
        Pe_star = set([])
        with open(path_module, 'r', encoding='utf-8') as f:
            for line in f.readlines():
                line = line.strip()
                if not line:
                    continue
                key = canonical_axiom(line)
                if key not in self.axiom2e_id:
                    raise RuntimeError(f"locality module returned an unknown axiom: {line}")
                Pe_star.add(self.axiom2e_id[key])
        return Pe_star

    def unfold_D(self, D):
        """Record C_D for the definer D (and the definers below it), rebuilt from the clauses
        not D u C of D: one conjunct per clause, a tuple of rendered literals and (quantifier,
        role, child definer) triples. Only |C_D| is computed here; the string is rendered when
        first needed (LazyCD), since C_D can be exponentially larger than cl(O) and most of
        them are never used. Definers are processed child first, without recursion."""
        table = self.D2CD
        if D in table.lengths:
            return table.lengths[D]
        order, stack, seen = [], [(D, False)], set()
        while stack:
            d, done = stack.pop()
            if done:
                order.append(d)
                continue
            if d in seen or d in table.lengths:
                continue
            seen.add(d)
            stack.append((d, True))
            # clauses and literals in a run-independent order: the order of the definitions
            # and of their parts gives the new expressions their ids
            if self.has_node(d):
                for e_id in sorted(self.get_forward_star(d), key=_edge_order):
                    for n in sorted(self.get_hyperedge_head(e_id), key=_node_key):
                        if isinstance(n, frozenset):
                            D_next, _ = self.get_role_and_definer(n)
                            if D_next not in seen and D_next not in table.lengths:
                                stack.append((D_next, False))
        for d in order:
            conjuncts = []
            if self.has_node(d):
                for e_id in sorted(self.get_forward_star(d), key=_edge_order):
                    parts = []
                    for n in sorted(self.get_hyperedge_tail(e_id), key=_node_key):
                        if n != d and n != 0:
                            assert isinstance(n, int)
                            parts.append(f"(not <{self.id2concept[n]}>)")
                    for n in sorted(self.get_hyperedge_head(e_id), key=_node_key):
                        if isinstance(n, int):
                            if n != -1:
                                parts.append(f"<{self.id2concept[n]}>")
                        else:
                            assert isinstance(n, frozenset)
                            D_next, r = self.get_role_and_definer(n)
                            parts.append(('some' if 'E' in n else 'all', self.role_name(r), D_next))
                    conjuncts.append(tuple(parts))
            table.define(d, conjuncts)
            log("D and |C_D|:", d, table.lengths[d])
        return table.lengths[D]

    def _cd_length(self, D):
        # |C_D| without rendering C_D
        return self.D2CD.lengths[D]

    def getedgelength(self, e_id):
        len_e = 0

        # compute length of head (in a run-independent order, see output_key)
        for n in sorted(self.get_hyperedge_head(e_id), key=_node_key):
            if isinstance(n, str):
                # concept built by conD-Elim / D-Prop, not a definer
                assert n[0] != 'D'
                len_e += self.D2CD.exprs.length[self.node_expr(n)]
            elif isinstance(n, frozenset):
                len_e += 1
                definer, _ = self.get_role_and_definer(n)
                assert self._cd_length(definer) >= 1
                len_e += self._cd_length(definer)
            else:
                # n is an atomic concept
                len_e += 1

        # compute length of tail
        for n in sorted(self.get_hyperedge_tail(e_id), key=_node_key):
            if isinstance(n, int):
                # n is atomic concept
                len_e += 1
            elif isinstance(n, str):
                if n[0] == 'D':
                    assert self._cd_length(n) >= 1
                    len_e += self._cd_length(n)
                else:
                    len_e += self.D2CD.exprs.length[self.node_expr(n)]
            else:
                # n is Qr.D_next
                D, _ = self.get_role_and_definer(n)
                assert self._cd_length(D) >= 1
                len_e += self._cd_length(D) + 1

        return len_e

    def getDeductLength(self, edges=None):
        # return the number of edges and the sum of length of each edges
        if edges == None:
            edges = self.get_hyperedge_id_set()

        sumLenEdge = 0
        max_length = 0
        len_dm = 0
        for e_id in edges:
            definerInTail = {n for n in self.get_hyperedge_tail(e_id) if isinstance(n, str) and n[0] == 'D'}
            if definerInTail:
                log(self.get_hyperedge_attributes(e_id))
                assert len(definerInTail)==1
                continue
            len_dm += 1
            len_e_id = self.getedgelength(e_id)
            # log("length:", len_e_id, self.get_hyperedge_attributes(e_id))
            if len_e_id > max_length:
                max_length = len_e_id
            sumLenEdge += len_e_id

        return len_dm, sumLenEdge, max_length

    def getLength(self, edges=None):
        """Number of axioms, their total length and the maximal length of an axiom of the
        ontology written by hypergraph2ont(..., 'gmStar') for the edges (default: all; an empty
        collection is empty). The length of an axiom is computed from the same expressions it
        is written from (output_key)."""
        edges = self.output_edges(edges)
        E = self.D2CD.exprs
        sumLenEdge = 0
        max_length = 0
        for e_id in edges:
            lhs, rhs = self.output_key(e_id)
            len_e_id = E.length[lhs] + E.length[rhs]
            if len_e_id > max_length:
                max_length = len_e_id
            sumLenEdge += len_e_id

        return len(edges), sumLenEdge, max_length


def minimal_sets(sets, order_key):
    """The keys of the dict sets (key -> frozenset) whose set is not a superset of the set of
    another key (of equal sets, the first by order_key). By increasing size; a kept set is
    indexed under its rarest element after its whole size class (equal sizes are compared only
    for equality), and a set is compared only with the indexed sets of its own elements."""
    freq = {}
    for v in sets.values():
        for x in v:
            freq[x] = freq.get(x, 0) + 1
    order = sorted(sets, key=lambda k: (len(sets[k]), order_key(k)))
    keep, index, batch, equal = [], {}, [], set()
    for i, k in enumerate(order):
        v = sets[k]
        if i and len(v) != len(sets[order[i - 1]]):
            for b in batch:
                index.setdefault(min(sets[b], key=lambda x: (freq[x], x)), []).append(b)
            batch, equal = [], set()
        if not v:
            return [k]   # an empty set (the first, by size) is a subset of every set
        if v in equal or any(sets[o] <= v for x in v for o in index.get(x, ())):
            continue
        keep.append(k)
        batch.append(k)
        equal.add(v)
    return keep


class ExprTable:
    """Hash-consed concept expressions: a DAG in which equal subexpressions are stored once,
    identified by an int id. Nodes: ('top',), ('bot',), ('name', '<IRI>'), ('not', c),
    ('some' | 'all', role IRI, c) and ('and' | 'or', frozenset of ids). Conjunctions and
    disjunctions are flattened, owl:Thing / owl:Nothing are dropped from them or absorb them,
    duplicates are removed, and restrictions on one role are merged (A r.C n A r.D = A r.(C n D),
    E r.C u E r.D = E r.(C u D)), so that equal ids mean equal expressions up to the order of
    operands (and to these equivalences). The length (paper, Section 2) of a node is computed
    when it is created; its string only when it is rendered: ofn (OWL functional syntax, the
    output) or text (the internal lisp-like syntax, also read by parse). Names are rendered
    as they are stored, never re-read. Children are created before their parents; rendering and
    parsing are iterative, merging recurses at most MERGE_DEPTH levels."""

    def __init__(self):
        self.ids = {}
        self.nodes = []
        self.length = []
        self._active = False    # inside a request (see _request)
        self._roots = None      # operands of the current request, until its size is counted
        self._extra = None      # budget of the current request beyond MERGE_BUDGET, once counted
        # stable (run-independent) sort key, used to make choices deterministic without
        # rendering: ids depend on creation order, which depends on set iteration order
        self.digest = []
        self._text = {}
        self._ofn = {}      # rendered strings of the small nodes only (see ofn)
        self._parsed = {}
        self._reqmemo = {}  # request key -> result of the request (see _request)
        self._jmemo = {}    # (kind, operand ids) -> complete result of _junction (one request)
        self._cutmemo = {}  # ((kind, operand ids), depth) -> incomplete result (one request)
        self._cuts = 0      # number of merges / factorings skipped so far (budget, depth)
        self._pathmemo = {}     # (node, quantifier, deep) -> paths (_paths)
        self._pathcount = {}    # quantifier -> node -> number of paths (_path_count)
        self._prefixes = {}     # (prefix, role) -> prefix id (_prefix_id)
        self.merge_budget = self.MERGE_BUDGET
        self.TOP = self._intern(('top',))
        self.BOT = self._intern(('bot',))

    def _intern(self, node):
        i = self.ids.get(node)
        if i is not None:
            return i
        kind = node[0]
        if kind in ('top', 'bot', 'name'):
            length, key = 1, "\x00".join(node)
        elif kind == 'not':
            length, key = self.length[node[1]], "not\x00" + self.digest[node[1]]
        elif kind in ('some', 'all'):
            length, key = 1 + self.length[node[2]], f"{kind}\x00{node[1]}\x00{self.digest[node[2]]}"
        else:
            length = sum(self.length[c] for c in node[1])
            key = kind + "\x00" + "\x00".join(sorted(self.digest[c] for c in node[1]))
        i = len(self.nodes)
        self.ids[node] = i
        self.nodes.append(node)
        self.length.append(length)
        self.digest.append(hashlib.sha1(key.encode('utf-8')).hexdigest())
        return i

    def name(self, iri_text):
        # iri_text: '<IRI>'
        return self._intern(('name', iri_text))

    def neg(self, c):
        return self._intern(('not', c))

    def quant(self, q, role, c):
        # q: 'some' / 'all', role: IRI without brackets
        return self._intern((q, role, c))

    # nesting depth up to which same-role restrictions are merged and fillers factored
    # (_junction, _factor share this budget); deeper ones are kept apart, which is equivalent
    # too (bounds the recursion)
    MERGE_DEPTH = 150
    # number of distinct (not memoised) restriction merges that one request may perform for each
    # role group of its top level: the memo only helps for equal operand sets, and a DAG of
    # linear size can request exponentially many different merges (audit round 5: universal
    # fillers that collect a different subset of obligations along every path); beyond it
    # restrictions are kept apart, which is equivalent too. The budget belongs to a request
    # (_request), not to the table (audit round 6: a table-wide budget used up by one part of
    # the ontology, or by the statistics of gm, disabled the merges of every later expression,
    # e.g. the factoring A u.(P u F) n A u.(Q u F) = A u.((P n Q) u F) of a linear chain, whose
    # output became exponential), and every role group of its top level has its own (audit
    # round 7: a costly group used up the budget of an independent, cheap one). It is
    # max(MERGE_BUDGET, MERGE_FACTOR * N), N the number of concept names in the DAG below the
    # operands of the request (counted only once MERGE_BUDGET is used up): merging creates no
    # names, so the budget does not grow along a chain of requests that each take the previous
    # result as operand, and N is at most the number of names of the input, so the work stays
    # polynomial: per request, at most (number of top-level role groups) * MERGE_FACTOR * N
    # merges (each followed by a factoring of polynomial cost) and one traversal of the table.
    #
    # The result of a request depends on its operands only (audit round 7: it depended on the
    # order of the requests, which follows set iteration, so runs of one input could differ):
    # the budget is a function of the operands, the memos of merges are local to the request
    # (a result memoised by an earlier request would be used without spending the budget that
    # computing it costs, and an incomplete one was computed with another budget), and the work
    # is done in an order that does not depend on node ids (role groups by role, clauses of a
    # factoring by size and digest, _factor_clauses), which depend on creation order. Results of
    # whole requests are memoised (_reqmemo), which is consistent for that reason.
    MERGE_BUDGET = 1000
    MERGE_FACTOR = 8

    def _request(self, fn, key, roots, *args):
        """fn(*args) as one request: a call of conj, disj or factor from outside the table (the
        calls made while computing it belong to it); key: its arguments, for the memo of
        requests; roots: its operands (node ids), for the budget. The memos of merges
        (_jmemo, _cutmemo) live for one request; the result of the request, a function of its
        operands only (see MERGE_BUDGET), is memoised by key."""
        if self._active:
            return fn(*args)
        res = self._reqmemo.get(key)
        if res is not None:
            return res
        self._active = True
        self.merge_budget = self.MERGE_BUDGET
        self._roots, self._extra = roots, None
        self._jmemo, self._cutmemo = {}, {}
        try:
            res = fn(*args)
        finally:
            self._active = False
            self._roots = self._extra = None
            self._jmemo, self._cutmemo = {}, {}
        self._reqmemo[key] = res
        return res

    def _budget_left(self):
        # True if the current role group may perform one more merge (see MERGE_BUDGET)
        if self.merge_budget > 0:
            return True
        if self._extra is None:
            seen, stack = set(), list(self._roots)
            while stack:
                x = stack.pop()
                if x not in seen:
                    seen.add(x)
                    stack.extend(self._children(self.nodes[x]))
            names = sum(1 for x in seen if self.nodes[x][0] == 'name')
            self._extra = max(0, self.MERGE_FACTOR * names - self.MERGE_BUDGET)
            self.merge_budget += self._extra
        return self.merge_budget > 0

    def _junction(self, kind, cs, depth=0):
        unit, zero = (self.TOP, self.BOT) if kind == 'and' else (self.BOT, self.TOP)
        if len(cs) == 1:
            # one operand: the junction is the operand itself (an existing node); not copying
            # its operands keeps e.g. the key of a clause  not D u P_i  (output_key) O(1)
            # instead of O(|C_D|) for a C_D with many conjuncts
            for c in cs:
                return c
        items = set()
        for c in cs:
            node = self.nodes[c]
            if node[0] == kind:
                items.update(node[1])
            elif c == zero:
                return zero
            elif c != unit:
                items.add(c)
        # memoised: a DAG of shared expressions requests the same merge many times (e.g. the
        # fillers of A r.X_i n A s.X_i with X_i = A r.X_(i+1) n A s.X_(i+1) and Y_i alike: the
        # merge of X_0 n Y_0 asks for X_1 n Y_1 under r and under s, and so on: 2^n calls
        # without the memo, n with it). A complete result depends on the operands only.
        key = (kind, frozenset(items))
        res = self._jmemo.get(key)
        if res is None:
            res = self._cutmemo.get((key, depth))
            if res is not None:
                self._cuts += 1     # the result that uses it is incomplete too
            else:
                cuts = self._cuts
                res = self._junction_items(kind, items, depth, unit, zero)
                if self._cuts == cuts:
                    self._jmemo[key] = res
                else:
                    self._cutmemo[(key, depth)] = res
        return res

    def _junction_items(self, kind, items, depth, unit, zero):
        # exact ALC identities: A r.C n A r.D = A r.(C n D) and E r.C u E r.D = E r.(C u D);
        # the restrictions on one role are merged into one, whose filler is built (and merged)
        # the same way, and factored (factor): A r.(P u T) n A r.(Q u T) = A r.((P n Q) u T),
        # E r.(P n T) u E r.(Q n T) = E r.((P u Q) n T), so a shared part of the fillers is
        # written once. Operands are already merged, so only the restrictions of different
        # operands can share a role.
        q = 'all' if kind == 'and' else 'some'
        inner = 'or' if kind == 'and' else 'and'
        if len(items) > 1:
            groups = {}
            for c in items:
                node = self.nodes[c]
                if node[0] == q:
                    groups.setdefault(node[1], []).append(c)
            for role, group in sorted(groups.items()):
                if len(group) > 1:
                    if depth == 0:
                        # every role group of the top level has its own budget (MERGE_BUDGET)
                        self.merge_budget = self.MERGE_BUDGET + (self._extra or 0)
                    if depth >= self.MERGE_DEPTH or not self._budget_left():
                        self._cuts += 1     # kept apart (equivalent)
                        continue
                    self.merge_budget -= 1
                    items.difference_update(group)
                    filler = self.factor([self.operands(self.nodes[c][2], inner) for c in group],
                                         kind, depth + 1)
                    merged = self.quant(q, role, filler)
                    if merged == zero:
                        return zero
                    if merged != unit:
                        items.add(merged)
        if not items:
            return unit
        if len(items) == 1:
            return next(iter(items))
        return self._intern((kind, frozenset(items)))

    def conj(self, cs):
        cs = list(cs)
        return self._request(self._junction, ('and', frozenset(cs)), cs, 'and', cs)

    def operands(self, c, kind):
        node = self.nodes[c]
        return node[1] if node[0] == kind else frozenset((c,))

    # bounds of the recursive syntactic test of is_tautology (nesting depth, nodes visited)
    TAUTOLOGY_DEPTH = 32
    TAUTOLOGY_WORK = 20000

    def is_tautology(self, lhs, rhs):
        """True if lhs SubClassOf rhs is valid for a simple syntactic reason. With L the
        conjuncts of lhs and R the disjuncts of rhs, x is *covered* (lhs n x <= rhs) if x is in R,
        its complement (_complement_in, e.g. E r.C for A r.(not C)) is in L, x is a disjunction
        of covered concepts or a conjunction with a covered conjunct; dually x is *implied*
        (lhs <= rhs u x) if x is in L, its complement is in R, x is a conjunction of implied
        concepts or a disjunction with an implied disjunct. lhs <= rhs is valid if lhs is bottom,
        rhs is top, lhs = rhs, a conjunct of lhs is covered or a disjunct of rhs is implied
        (lhs n c = lhs, rhs u d = rhs). E.g. (P u not Q) n Q <= P, and ((P n Q) u R) <= P u R, a
        defining clause of a definer with C_D = (P n Q) u R once D is replaced by C_D (factor).
        Restrictions are also compared path by path (audit round 6: merging E r.P u E r.Q into
        E r.(P u Q) hid the complement of A r.(not P)), down the restrictions themselves (audit
        round 7: a comparison of enumerated paths needs both sides split to the same depth, which
        a large DAG prevents). For a role word w, let R_w be the concepts reached from R by w
        through existential restrictions (R_() = R; for E r.C in R_w, the disjuncts of C are in
        R_wr), so E w.y <= rhs for y in R_w; and L_w those reached from L through universal
        restrictions, so lhs <= A w.y for y in L_w. A concept y reached by w inside an
        existential restriction x (x itself by the empty word, then the disjuncts of the
        filler of an existential restriction y by wr) is covered (lhs n E w.y <= rhs) if y is
        in R_w, its complement is in L_w, or y is an existential restriction E r.C all of whose
        disjuncts of C are covered at wr (E w.E r.(C_1 u ... u C_m) = E wr.C_1 u ... u E wr.C_m);
        x is covered if it is covered at the empty word. Dually for an implied universal
        restriction, with L_w and R_w exchanged. The recursion is bounded (TAUTOLOGY_DEPTH,
        TAUTOLOGY_WORK; beyond, not covered / implied), memoised per call (the result for y at
        w depends on w only through R_w and L_w) and visits operands in digest order, so its
        result does not depend on node ids."""
        if lhs == self.BOT or rhs == self.TOP or lhs == rhs:
            return True
        conjuncts, disjuncts = self.operands(lhs, 'and'), self.operands(rhs, 'or')
        if conjuncts & disjuncts:
            return True
        memo, steps = {}, {}
        work = [self.TAUTOLOGY_WORK]
        digest = self.digest.__getitem__

        def step(reached, q, role):
            # the concepts reached from those of reached by one more role (through Q role.C)
            key = (reached, q, role)
            res = steps.get(key)
            if res is None:
                inner = 'or' if q == 'some' else 'and'
                out = set()
                for y in reached:
                    node = self.nodes[y]
                    if node[0] == q and node[1] == role:
                        out.update(self.operands(node[2], inner))
                res = steps[key] = frozenset(out)
            return res

        def by_path(y, q, mine, other, depth):
            # y reached by some word w inside a Q-restriction; mine / other: the concepts
            # reached by w from the side of y (R for q = some) / from the opposite side
            if y in mine or self._complement_in(y, other) or self._complement_of(y) in other:
                return True
            node = self.nodes[y]
            if node[0] != q or not (mine or other) or depth >= self.TAUTOLOGY_DEPTH:
                return False
            key = (y, mine, other)
            res = memo.get(key)
            if res is not None:
                return res
            if work[0] <= 0:
                return False
            work[0] -= 1
            inner, dual = ('or', 'all') if q == 'some' else ('and', 'some')
            mine2, other2 = step(mine, q, node[1]), step(other, dual, node[1])
            res = memo[key] = all(by_path(c, q, mine2, other2, depth + 1)
                                  for c in sorted(self.operands(node[2], inner), key=digest))
            return res

        def test(x, covered, depth):
            # covered: lhs n x <= rhs; otherwise implied: lhs <= rhs u x
            key = (x, covered)
            res = memo.get(key)
            if res is not None:
                return res
            mine, other = (disjuncts, conjuncts) if covered else (conjuncts, disjuncts)
            res = x in mine or self._complement_in(x, other)
            if not res and self.nodes[x][0] == ('some' if covered else 'all'):
                res = by_path(x, 'some' if covered else 'all', mine, other, 0)
            if not res and depth < self.TAUTOLOGY_DEPTH and work[0] > 0:
                work[0] -= 1
                node = self.nodes[x]
                if node[0] in ('and', 'or'):
                    every = (node[0] == 'or') == covered
                    ops = sorted(node[1], key=digest)
                    if every:
                        res = all(test(y, covered, depth + 1) for y in ops)
                    else:
                        res = any(test(y, covered, depth + 1) for y in ops)
            memo[key] = res
            return res

        return (any(test(c, True, 0) for c in sorted(conjuncts, key=digest))
                or any(test(d, False, 0) for d in sorted(disjuncts, key=digest)))

    # the paths of a restriction are enumerated if there are at most
    # max(PATH_LIMIT, number of nodes of the table) of them (else split one level only)
    PATH_LIMIT = 1000

    def side_paths(self, x, q, deep=True):
        """The paths (_paths) of the disjuncts (q = 'some') / conjuncts (q = 'all') of x
        (owl:Nothing / owl:Thing left out): x is equivalent to their disjunction /
        conjunction."""
        neutral, kind = (self.BOT, 'or') if q == 'some' else (self.TOP, 'and')
        out = set()
        for c in self.operands(x, kind):
            if c != neutral:
                out.update(self._paths(c, q, deep))
        return out

    def _paths(self, x, q, deep=True):
        """The paths of the concept x for q = 'some' (q = 'all'): pairs (prefix, a) such that x
        is equivalent to the disjunction (conjunction) of the concepts Q r_1. ... Q r_k. a, where
        Q is E (A), r_1 ... r_k the roles of the prefix (an id of _prefix, () for k = 0) and a
        is not a Q-restriction. By the exact identities E r.(C_1 u ... u C_m) =
        E r.C_1 u ... u E r.C_m and A r.(C_1 n ... n C_m) = A r.C_1 n ... n A r.C_m, applied
        down chains of restrictions (audit round 6: E r.E s.(P u Q) entails E r.E s.(P u Q u B),
        which a split of one level does not show). Equal paths are equal pairs, so two concepts
        can be compared as sets of paths. A DAG can have exponentially many paths: if x has more
        than max(PATH_LIMIT, number of nodes) paths, the identity is applied at the top level
        only ((r), C_i), also exact; so it is with deep=False. Cached per node."""
        key = (x, q, deep)
        res = self._pathmemo.get(key)
        if res is not None:
            return res
        node = self.nodes[x]
        inner = 'or' if q == 'some' else 'and'
        if node[0] != q:
            res = frozenset((((), x),))
        elif deep and self._path_count(x, q, max(self.PATH_LIMIT, len(self.nodes))):
            out, seen, stack = set(), set(), [(x, ())]
            while stack:
                y, prefix = stack.pop()
                if (y, prefix) in seen:
                    continue
                seen.add((y, prefix))
                ny = self.nodes[y]
                if ny[0] == q:
                    p = self._prefix_id(prefix, ny[1])
                    stack.extend((c, p) for c in self.operands(ny[2], inner))
                else:
                    out.add((prefix, y))
            res = frozenset(out)
        else:
            p = self._prefix_id((), node[1])
            res = frozenset((p, c) for c in self.operands(node[2], inner))
        self._pathmemo[key] = res
        return res

    def _prefix_id(self, prefix, role):
        # interned role sequence: prefix + (role,), as a small hashable id
        key = (prefix, role)
        p = self._prefixes.get(key)
        if p is None:
            p = self._prefixes[key] = (len(self._prefixes) + 1,)
        return p

    def _path_count(self, x, q, limit):
        """Whether x has at most limit paths for q (_paths). The number of paths of a node (1
        for a node that is not a Q-restriction, else the sum over the operands of its filler)
        is memoised per node (an exact int, of O(d log w) bits for a DAG of depth d and filler
        width w); iterative."""
        inner = 'or' if q == 'some' else 'and'
        memo = self._pathcount.setdefault(q, {})
        stack = [x]
        while stack:
            y = stack[-1]
            if y in memo:
                stack.pop()
                continue
            ny = self.nodes[y]
            if ny[0] != q:
                memo[y] = 1
                stack.pop()
                continue
            ops = self.operands(ny[2], inner)
            missing = [c for c in ops if c not in memo]
            if missing:
                stack.extend(missing)
                continue
            stack.pop()
            memo[y] = sum(memo[c] for c in ops)
        return memo[x] <= limit

    def _complement_in(self, x, ops):
        """Is (an existing node equivalent to) the complement of x one of ops? The complement
        of not y is y, that of y is not y, and the dual restriction with the complementary
        filler: not E r.C = A r.(not C), not A r.C = E r.(not C), with not top = bot (e.g.
        E r.top u A r.bot, left by conD-Elim (A r.bot) and D-Prop (E r.top), is valid: an
        element has an r-successor or none). Nothing is created."""
        node = self.nodes[x]
        if node[0] == 'not':
            return node[1] in ops
        if node[0] in ('some', 'all'):
            comp = self._complement_of(node[2])
            if comp is None:
                return False
            dual = self.ids.get(('all' if node[0] == 'some' else 'some', node[1], comp))
            return dual is not None and dual in ops
        neg = self.ids.get(('not', x))
        return neg is not None and neg in ops

    def _complement_of(self, x):
        # id of an existing node equivalent to the complement of x, or None (nothing is created)
        if x == self.TOP:
            return self.BOT
        if x == self.BOT:
            return self.TOP
        node = self.nodes[x]
        if node[0] == 'not':
            return node[1]
        return self.ids.get(('not', x))

    def disj(self, cs):
        cs = list(cs)
        return self._request(self._junction, ('or', frozenset(cs)), cs, 'or', cs)

    def parse(self, text):
        """Id of a concept written in the lisp-like syntax (e.g. by render_concept, D-Prop or
        conD-Elim). Iterative."""
        i = self._parsed.get(text)
        if i is not None:
            return i
        tokens = _tokenize(text)
        stack, result, pos = [], None, 0
        while pos < len(tokens):
            tok = tokens[pos]
            pos += 1
            if tok == "(":
                stack.append((tokens[pos], []))
                pos += 1
                continue
            if tok == ")":
                kw, args = stack.pop()
                if kw == 'not':
                    val = self.neg(args[0])
                elif kw in ('some', 'all'):
                    val = self.quant(kw, args[0], args[1])
                elif kw == 'and':
                    val = self.conj(args)
                elif kw == 'or':
                    val = self.disj(args)
                else:
                    raise ValueError(f"cannot parse concept {text!r}")
            elif stack and stack[-1][0] in ('some', 'all') and not stack[-1][1]:
                val = tok[1:-1] if tok.startswith("<") else tok  # the role
            elif tok == "owl:Thing":
                val = self.TOP
            elif tok == "owl:Nothing":
                val = self.BOT
            else:
                val = self.name(tok)
            if stack:
                stack[-1][1].append(val)
            else:
                result = val
        if result is None or stack:
            raise ValueError(f"cannot parse concept {text!r}")
        self._parsed[text] = result
        return result

    def _children(self, node):
        kind = node[0]
        if kind == 'not':
            return (node[1],)
        if kind in ('some', 'all'):
            return (node[2],)
        if kind in ('and', 'or'):
            return tuple(node[1])
        return ()

    def text(self, i):
        """The string of node i (operands sorted); only the nodes below i are rendered, each
        once. Iterative."""
        t = self._text.get(i)
        if t is not None:
            return t
        stack = [i]
        while stack:
            j = stack[-1]
            if j in self._text:
                stack.pop()
                continue
            node = self.nodes[j]
            missing = [c for c in self._children(node) if c not in self._text]
            if missing:
                stack.extend(missing)
                continue
            stack.pop()
            kind = node[0]
            if kind == 'top':
                t = "owl:Thing"
            elif kind == 'bot':
                t = "owl:Nothing"
            elif kind == 'name':
                t = node[1]
            elif kind == 'not':
                t = f"(not {self._text[node[1]]})"
            elif kind in ('some', 'all'):
                t = f"({kind} <{node[1]}> {self._text[node[2]]})"
            else:
                t = f"({kind} {' '.join(sorted(self._text[c] for c in node[1]))})"
            self._text[j] = t
            self._parsed.setdefault(t, j)
        return self._text[i]

    _OFN = {'not': 'ObjectComplementOf', 'some': 'ObjectSomeValuesFrom', 'all': 'ObjectAllValuesFrom',
            'and': 'ObjectIntersectionOf', 'or': 'ObjectUnionOf'}
    # operand order in the written output: names (and their complements), then existential,
    # universal restrictions, then the rest
    _OFN_RANK = {'top': 0, 'bot': 0, 'name': 0, 'not': 0, 'some': 1, 'all': 2, 'and': 3, 'or': 3}

    # nodes up to this length have their rendered string cached (and sorted by it); larger
    # operands are sorted by their digest and streamed, never cached
    OFN_CACHE_LENGTH = 64

    def _ofn_key(self, c):
        # sort key of an operand in the written output
        rank = self._OFN_RANK[self.nodes[c][0]]
        if self.length[c] <= self.OFN_CACHE_LENGTH:
            return (rank, 0, self._ofn_small(c))
        return (rank, 1, self.digest[c])

    def _ofn_small(self, i):
        # ofn of a node of length <= OFN_CACHE_LENGTH (so are the nodes below it), cached
        cache = self._ofn
        t = cache.get(i)
        if t is not None:
            return t
        stack = [i]
        while stack:
            j = stack[-1]
            if j in cache:
                stack.pop()
                continue
            node = self.nodes[j]
            missing = [c for c in self._children(node) if c not in cache]
            if missing:
                stack.extend(missing)
                continue
            stack.pop()
            kind = node[0]
            if kind == 'top':
                t = "owl:Thing"
            elif kind == 'bot':
                t = "owl:Nothing"
            elif kind == 'name':
                t = node[1]
            elif kind == 'not':
                t = f"ObjectComplementOf({cache[node[1]]})"
            elif kind in ('some', 'all'):
                t = f"{self._OFN[kind]}(<{node[1]}> {cache[node[2]]})"
            else:
                ops = sorted((self._OFN_RANK[self.nodes[c][0]], 0, cache[c]) for c in node[1])
                t = f"{self._OFN[kind]}({' '.join(o for _, _, o in ops)})"
            cache[j] = t
        return cache[i]

    def ofn(self, i):
        """Node i in OWL functional syntax (operands in a fixed order: _OFN_RANK, then their
        text if small, else their digest), rendered from the nodes: the IRI of a name is copied
        as it is, never re-read. Iterative; streamed into a list of fragments, so the memory is
        linear in the length of the result: only the strings of small nodes are cached (caching
        every subexpression's string would be quadratic for a nested chain E r.E r. ... B)."""
        if self.length[i] <= self.OFN_CACHE_LENGTH:
            return self._ofn_small(i)
        out = []
        stack = [i]
        while stack:
            x = stack.pop()
            if isinstance(x, str):
                out.append(x)
                continue
            if self.length[x] <= self.OFN_CACHE_LENGTH:
                out.append(self._ofn_small(x))
                continue
            node = self.nodes[x]
            kind = node[0]
            if kind == 'not':
                stack += [")", node[1], "ObjectComplementOf("]
            elif kind in ('some', 'all'):
                stack += [")", node[2], f"{self._OFN[kind]}(<{node[1]}> "]
            else:
                ops = sorted(node[1], key=self._ofn_key)
                stack.append(")")
                for k in range(len(ops) - 1, -1, -1):
                    stack.append(ops[k])
                    if k:
                        stack.append(" ")
                stack.append(f"{self._OFN[kind]}(")
        return "".join(out)

    def factor(self, clauses, kind='and', depth=0):
        """Id of an expression equivalent to the conjunction of the clauses (each an iterable
        of literal ids, read as a disjunction). Clauses that are supersets of others are dropped
        (absorption), and a literal L shared by several clauses is factored out of them:
        (L u E_1) n ... n (L u E_k) = L u (E_1 n ... n E_k), the other clauses staying outside;
        this is repeated inside E_1 n ... n E_k and for the remaining clauses. The literal that
        saves most length is chosen first (ties broken by the stable digest), so a large
        restriction copied by the CNF into several clauses of a definer is written once, even if
        the definer has other, unrelated clauses. kind='or': the dual (a disjunction of terms,
        each a conjunction: (L n E_1) u ... u (L n E_k) = L n (E_1 u ... u E_k)). depth: the
        nesting budget used so far (MERGE_DEPTH, shared with _junction)."""
        clauses = [frozenset(c) for c in clauses]
        return self._request(self._factor_clauses, ('factor', kind, depth, frozenset(clauses)),
                             [x for c in clauses for x in c], clauses, kind, depth)

    def _factor_clauses(self, clauses, kind, depth):
        # an order independent of node ids (see MERGE_BUDGET): by size, then digests
        cls = sorted(set(frozenset(c) for c in clauses),
                     key=lambda c: (len(c), sorted(self.digest[x] for x in c)))
        unit, zero = (self.TOP, self.BOT) if kind == 'and' else (self.BOT, self.TOP)
        if not cls:
            return unit
        if not cls[0]:
            return zero   # an empty clause (bottom) / an empty term (top)
        # absorption by increasing size: distinct clauses of one size never subsume each other,
        # so a clause is compared only with the kept strictly smaller ones indexed under one of
        # its literals (each kept clause is indexed under its smallest literal after its whole
        # size class), not with every kept clause (n singleton conjuncts: n lookups instead of
        # n^2 / 2 subset tests)
        minimal, index, batch, size = [], {}, [], None
        for c in cls:
            if len(c) != size:
                for b in batch:
                    index.setdefault(min(b), []).append(b)
                batch, size = [], len(c)
            if any(m <= c for x in c for m in index.get(x, ())):
                continue
            minimal.append(c)
            batch.append(c)
        # (P u T) n (Q u (S n T)) = (P u T) n (Q u S) n (Q u T), and dually.
        # Expose T for factoring only when saving a copy of T pays for duplicating Q.
        # Two disjoint binary clauses become three, once per request to factor.
        # This is an equivalence even before C_D substitution, so all proofs still apply.
        if (depth < self.MERGE_DEPTH and len(minimal) == 2 and all(len(c) == 2 for c in minimal)
                and minimal[0].isdisjoint(minimal[1])):
            for a, b in (minimal, minimal[::-1]):
                for x in sorted(b, key=self.digest.__getitem__):
                    node = self.nodes[x]
                    if node[0] != kind or len(node[1]) != 2:
                        continue
                    q, = b - {x}
                    if q not in node[1] and any(self.length[t] > self.length[q] for t in a & node[1]):
                        pair = sorted(node[1], key=self.digest.__getitem__)
                        return self._factor([a] + [frozenset((q, y)) for y in pair], depth, kind)
        return self._factor(minimal, depth, kind)

    def _factor(self, cls, depth, kind='and'):
        # cls: non-empty clauses, none a subset of another (so neither are the residuals of
        # the clauses containing a literal, which are factored by the recursive call)
        inner = 'or' if kind == 'and' else 'and'
        parts = []
        while cls:
            best = None
            if len(cls) > 1 and depth >= self.MERGE_DEPTH:
                self._cuts += 1     # not factored (equivalent)
            elif len(cls) > 1:
                count = {}
                for c in cls:
                    for lit in c:
                        count[lit] = count.get(lit, 0) + 1
                cands = [lit for lit, k in count.items() if k > 1]
                if cands:
                    best = max(cands, key=lambda lit: ((count[lit] - 1) * self.length[lit], self.digest[lit]))
            if best is None:
                parts.extend(self._junction(inner, c, depth) for c in cls)
                break
            group = [c - {best} for c in cls if best in c]
            cls = [c for c in cls if best not in c]
            parts.append(self._junction(inner, [best, self._factor(group, depth + 1, kind)], depth))
        return self._junction(kind, parts, depth)

class LazyCD(dict):
    """Map definer D -> (C_D, |C_D|) whose strings are rendered on first access.
    unfold_D stores, for every definer, its conjuncts (one per clause with not-D) as tuples of
    rendered literals and (quantifier, role, child definer) triples (kept in self.conjuncts).
    C_D is built as a hash-consed expression (self.exprs, self.expr[D]) from the expressions of
    the child definers, with the clauses factored by ExprTable.factor, so that a child
    restriction that the clausifier copies into several CNF clauses is written once; |C_D| is
    the length of that expression, computed without rendering. The stored data never changes
    afterwards, so copies may share it."""

    def __init__(self):
        super().__init__()
        self.conjuncts = {}
        self.lengths = {}
        self.expr = {}
        self.exprs = ExprTable()

    def define(self, D, conjuncts):
        # the child definers are defined before D (unfold_D processes them child first)
        self.conjuncts[D] = conjuncts
        E = self.exprs
        clauses = [[E.parse(p) if isinstance(p, str) else E.quant(p[0], p[1], self.expr[p[2]])
                    for p in parts] for parts in conjuncts]
        self.expr[D] = E.factor(clauses)
        self.lengths[D] = E.length[self.expr[D]]

    def __contains__(self, D):
        return D in self.lengths or dict.__contains__(self, D)

    def __getitem__(self, D):
        if not dict.__contains__(self, D):
            if D not in self.lengths:
                raise KeyError(D)
            # renders only the subexpressions occurring in the factored C_D
            dict.__setitem__(self, D, (self.exprs.text(self.expr[D]), self.lengths[D]))
        return dict.__getitem__(self, D)

    def get(self, D, default=None):
        return self[D] if D in self else default

    def __deepcopy__(self, memo):
        return self
