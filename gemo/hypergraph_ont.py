import copy

from halp.directed_hypergraph import DirectedHypergraph
from queue import Queue
from itertools import product
from .tools import unfold, trans_back, log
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


class JavaTimeout(Exception):
    """A bundled jar did not finish within the remaining time budget."""


def remaining(deadline):
    import time
    return None if deadline is None else deadline - time.time()


class ChildProcesses:
    """The Java processes started for one GeMo run, by any thread (func_timeout runs parts of
    the pipeline in worker threads). terminate() stops and reaps them and refuses new ones, so
    that a time-out or a signal (SIGTERM) never leaves a JVM running after the run's workspace
    is deleted."""

    def __init__(self):
        self._procs = set()
        self._closed = False
        self._lock = threading.Lock()

    def start(self, command):
        with self._lock:
            if self._closed:
                raise JavaTimeout("the run was stopped")
            proc = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            self._procs.add(proc)
        return proc

    def discard(self, proc):
        with self._lock:
            self._procs.discard(proc)

    def terminate(self):
        with self._lock:
            self._closed = True
            procs = list(self._procs)
        for proc in procs:
            _stop(proc)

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
    """Terminate and reap a child process."""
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
    if group is not None:
        proc = group.start(command)
    else:
        proc = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    try:
        output, _ = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        _stop(proc)
        raise JavaTimeout("time limit reached")
    except BaseException:
        # e.g. SystemExit raised by the SIGTERM handler, or func_timeout stopping the thread
        _stop(proc)
        raise
    finally:
        if group is not None:
            group.discard(proc)
        if proc.stdout:
            proc.stdout.close()
    if proc.returncode != 0:
        tail = output.decode("utf-8", "replace")[-2000:]
        raise RuntimeError(f"command failed ({proc.returncode}): {' '.join(command)}\n{tail}")
    return subprocess.CompletedProcess(command, proc.returncode, output)


def _edge_order(e_id):
    # halp names hyperedges "e1", "e2", ...: write them in creation order
    return (len(e_id), e_id)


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
    # locality-module jar can be matched with the one we wrote, whatever the operand order
    tokens = _tokenize(text)
    pos = 0

    def parse():
        nonlocal pos
        tok = tokens[pos]
        pos += 1
        if pos < len(tokens) and tokens[pos] == "(":
            pos += 1
            args = []
            while tokens[pos] != ")":
                args.append(parse())
            pos += 1
            if tok in ("ObjectUnionOf", "ObjectIntersectionOf", "EquivalentClasses", "DisjointClasses"):
                args = sorted(args, key=repr)
            return (tok, tuple(args))
        return tok

    return parse()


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

        # record the partial order of D
        # { D: [D1,...]}, D1 \prec D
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
        while True:
            groups = {}
            for i, (tail, head) in enumerate(clauses):
                parents = frozenset(n for n in tail if isinstance(n, str))
                for n in head:
                    if isinstance(n, frozenset):
                        groups.setdefault(self.get_concept(n), {}).setdefault((n, parents), []).append(i)
            shared = {D: g for D, g in groups.items() if len(g) > 1}
            if not shared:
                return clauses
            for D in sorted(shared, key=lambda d: int(d[1:])):
                definitions = [(set(t), set(h)) for t, h in clauses if D in t]
                keys = sorted(shared[D], key=lambda k: (sorted(map(str, k[0])), sorted(k[1])))
                for literal, parents in keys[1:]:
                    D_new = f"D{next_id}"
                    next_id += 1
                    _, r = self.get_role_and_definer(literal)
                    Q = 'E' if 'E' in literal else 'A'
                    for i in shared[D][(literal, parents)]:
                        clauses[i][1] = (clauses[i][1] - {literal}) | {frozenset([Q, r, D_new])}
                    for t, h in definitions:
                        clauses.append([(t - {D}) | {D_new}, set(h)])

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

        # compute the transitive closure
        self.D_order = unfold(self.D_order)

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
        # render one node of a hyperedge as a concept (lisp-like syntax, converted to OWL
        # functional syntax by trans_back); type is 'idForm', 'originalForm' or 'gmStar'
        if n == 0:
            return 'owl:Thing'
        if n == -1:
            return 'owl:Nothing'
        if isinstance(n, int):
            return f'<{n}>' if type == 'idForm' else f'<{self.id2concept[n]}>'
        if isinstance(n, frozenset):
            D, r = self.get_role_and_definer(n)
            quantifier = 'some' if 'E' in n else 'all'
            role = r if type == 'idForm' else self.role_name(r)
            filler = self.D2CD[D][0] if type == 'gmStar' else f'<{D}>'
            return f"({quantifier} <{role}> {filler})"
        assert isinstance(n, str)
        if type == 'gmStar' and n in self.D2CD and _INTERNAL_DEFINER.match(n):
            return self.D2CD[n][0]
        if n[0] in "(<" or n.startswith('owl:'):
            # concept built by D-Prop / conD-Elim, already rendered
            return n
        return f"<{n}>"

    def edges2axiom(self, e_id, type):
        # compute C in LHS
        tail = set(self.get_hyperedge_tail(e_id))
        if len(tail) > 1:
            tail.discard(0)
        tail_list = sorted(self.render_concept(n, type) for n in tail)
        assert tail_list
        if len(tail_list) == 1:
            left_C = tail_list[0]
        else:
            left_C = f"(and {' '.join(tail_list)})"

        # compute C in RHS (\bot is neutral for disjunctions)
        head = set(self.get_hyperedge_head(e_id))
        if len(head) > 1:
            head.discard(-1)
        right_C_list_0, right_C_list_1, right_C_list_2 = [], [], []
        for n in head:
            rendered = self.render_concept(n, type)
            if isinstance(n, frozenset):
                (right_C_list_0 if 'E' in n else right_C_list_1).append(rendered)
            else:
                right_C_list_2.append(rendered)
        right_C_list_0.sort(key=lambda x: x.replace("<", "").replace(">", ""))
        right_C_list_1.sort(key=lambda x: x.replace("<", "").replace(">", ""))
        right_C_list_2.sort(key=lambda x: x.replace("<", "").replace(">", ""))
        right_C_list = right_C_list_2 + right_C_list_0 + right_C_list_1

        if len(right_C_list) == 0:
            right_C = "owl:Nothing"
        elif len(right_C_list) == 1:
            right_C = right_C_list[0]
        else:
            right_C = f"(or {' '.join(right_C_list)})"

        return trans_back(f"(implies {left_C} {right_C})")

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
            for e_id in sorted(self.get_hyperedge_id_set(), key=_edge_order):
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
        run_java([LOCALITY_JAR, "--ontology", path_ont, "--sig", path_sig, "--output", path_module],
                 timeout=remaining(getattr(self, "deadline", None)))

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
            if self.has_node(d):
                for e_id in self.get_forward_star(d):
                    for n in self.get_hyperedge_head(e_id):
                        if isinstance(n, frozenset):
                            D_next, _ = self.get_role_and_definer(n)
                            if D_next not in seen and D_next not in table.lengths:
                                stack.append((D_next, False))
        for d in order:
            conjuncts = []
            if self.has_node(d):
                for e_id in self.get_forward_star(d):
                    parts = []
                    for n in self.get_hyperedge_tail(e_id):
                        if n != d and n != 0:
                            assert isinstance(n, int)
                            parts.append(f"(not <{self.id2concept[n]}>)")
                    for n in self.get_hyperedge_head(e_id):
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

        # compute length of head
        for n in self.get_hyperedge_head(e_id):
            if isinstance(n, str):
                # concept rendered by conD-Elim / D-Prop, not a definer
                assert n[0] != 'D'
                len_e += rendered_length(n)
            elif isinstance(n, frozenset):
                len_e += 1
                definer, _ = self.get_role_and_definer(n)
                assert self._cd_length(definer) >= 1
                len_e += self._cd_length(definer)
            else:
                # n is an atomic concept
                len_e += 1

        # compute length of tail
        for n in self.get_hyperedge_tail(e_id):
            if isinstance(n, int):
                # n is atomic concept
                len_e += 1
            elif isinstance(n, str):
                if n[0] == 'D':
                    assert self._cd_length(n) >= 1
                    len_e += self._cd_length(n)
                else:
                    len_e += rendered_length(n)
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
        # return the number of edges and the sum of length of each edges
        if not edges:
            edges = self.get_hyperedge_id_set()

        sumLenEdge = 0
        max_length = 0
        for e_id in edges:
            len_e_id = self.getedgelength(e_id)
            # log("length:", len_e_id, self.get_hyperedge_attributes(e_id))
            if len_e_id > max_length:
                max_length = len_e_id
            sumLenEdge += len_e_id

        return len(edges), sumLenEdge, max_length


_IRI = re.compile(r"<[^>]*>")
_CONSTANT = re.compile(r"(?<![\w:])owl:(?:Thing|Nothing)(?![\w:])")


def rendered_length(text):
    """Length (paper, Section 2) of a concept in the lisp-like syntax of render_concept: every
    concept or role name (written <IRI>) counts 1, and every occurrence of owl:Thing or
    owl:Nothing outside an IRI counts 1; connectives and negation count 0."""
    names = len(_IRI.findall(text))
    return names + len(_CONSTANT.findall(_IRI.sub(" ", text)))


class LazyCD(dict):
    """Map definer D -> (C_D, |C_D|) whose strings are rendered on first access.
    unfold_D stores, for every definer, its conjuncts (one per clause with not-D) as tuples of
    rendered literals and (quantifier, role, child definer) triples. Disjuncts shared by all
    conjuncts are factored out: (C u E_1) n ... n (C u E_n) is written C u (E_1 n ... n E_n), and
    as C alone if some E_i is empty, so a child restriction that the clausifier copies into many
    CNF clauses of its parent is written once. |C_D| is the length of this rendering, computed
    without rendering. The stored data never changes afterwards, so copies may share it."""

    def __init__(self):
        super().__init__()
        self.conjuncts = {}
        self.lengths = {}

    @staticmethod
    def factor(conjuncts):
        """('nothing'|'thing', None), ('and', [frozenset of parts]) or
        ('or', (common parts, [frozenset of remaining parts]))."""
        if any(not parts for parts in conjuncts):
            return 'nothing', None
        if not conjuncts:
            return 'thing', None
        sets = list(dict.fromkeys(frozenset(parts) for parts in conjuncts))
        common = frozenset.intersection(*sets) if len(sets) > 1 else frozenset()
        if not common:
            return 'and', sets
        rests = [x - common for x in sets]
        if any(not x for x in rests):
            # one clause is the common part alone: it implies all the others
            return 'or', (common, [])
        return 'or', (common, rests)

    def define(self, D, conjuncts):
        self.conjuncts[D] = conjuncts

        def plen(p):
            return 1 if isinstance(p, str) else self.lengths[p[2]] + 1

        kind, data = self.factor(conjuncts)
        if kind in ('nothing', 'thing'):
            length = 1
        elif kind == 'and':
            length = sum(plen(p) for x in data for p in x)
        else:
            common, rests = data
            length = sum(plen(p) for p in common) + sum(plen(p) for x in rests for p in x)
        self.lengths[D] = length

    def __contains__(self, D):
        return D in self.lengths or dict.__contains__(self, D)

    def __getitem__(self, D):
        if not dict.__contains__(self, D):
            if D not in self.lengths:
                raise KeyError(D)
            # render the definers below D first (child first, without recursion)
            order, stack, seen = [], [(D, False)], set()
            while stack:
                d, done = stack.pop()
                if done:
                    order.append(d)
                    continue
                if d in seen or dict.__contains__(self, d):
                    continue
                seen.add(d)
                stack.append((d, True))
                for parts in self.conjuncts[d]:
                    for p in parts:
                        if not isinstance(p, str):
                            stack.append((p[2], False))
            for d in order:
                dict.__setitem__(self, d, (self._render(d), self.lengths[d]))
        return dict.__getitem__(self, D)

    def get(self, D, default=None):
        return self[D] if D in self else default

    def __deepcopy__(self, memo):
        return self

    def _render(self, D):
        # the children of D are already rendered (see __getitem__)
        def lit(p):
            return p if isinstance(p, str) else f"({p[0]} <{p[1]}> {dict.__getitem__(self, p[2])[0]})"

        def disj(parts):
            items = sorted(lit(p) for p in parts)
            return items[0] if len(items) == 1 else f"(or {' '.join(items)})"

        def conj(strs):
            strs = sorted(set(strs))
            return strs[0] if len(strs) == 1 else f"(and {' '.join(strs)})"

        kind, data = self.factor(self.conjuncts[D])
        if kind == 'nothing':
            return "owl:Nothing"
        if kind == 'thing':
            return "owl:Thing"
        if kind == 'and':
            return conj(disj(x) for x in data)
        common, rests = data
        if not rests:
            return disj(common)
        return f"(or {' '.join(sorted(lit(p) for p in common) + [conj(disj(x) for x in rests)])})"
