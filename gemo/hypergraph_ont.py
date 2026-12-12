import copy

from halp.directed_hypergraph import DirectedHypergraph
from queue import Queue
from itertools import product
from .tools import unfold, trans_back, log
import os
import re
import subprocess
import tempfile

# literals written by Ont2clauses.jar: "Er._D2" / "Ar._D2" (role restriction on a definer),
# "_D3" (definer), anything else is a concept name (IRI)
_ROLE_LITERAL = re.compile(r'^([EA])(.+)\.(_D[0-9]+)$')
_DEFINER = re.compile(r'^_D[0-9]+$')
_INTERNAL_DEFINER = re.compile(r'^D[0-9]+$')
OWL_THING = "http://www.w3.org/2002/07/owl#Thing"
OWL_NOTHING = "http://www.w3.org/2002/07/owl#Nothing"


_JAR_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "jars")
LOCALITY_JAR = os.path.join(_JAR_DIR, "locality-module.jar")
CLAUSES_JAR = os.path.join(_JAR_DIR, "Ont2clauses.jar")
JAVA = os.environ.get("GEMO_JAVA", "java")


def run_java(args, timeout=None):
    # run one of the bundled jars; raise an error if it fails (the prototype used
    # os.system and ignored failures)
    command = [JAVA] + (["-jar"] if args[0].endswith(".jar") else []) + list(args)
    proc = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
    if proc.returncode != 0:
        tail = proc.stdout.decode("utf-8", "replace")[-2000:]
        raise RuntimeError(f"command failed ({proc.returncode}): {' '.join(command)}\n{tail}")
    return proc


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

        self.D2CD = {}  # C : [C_D, len(C_D)]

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
        body = line.strip()
        if not body:
            return None
        if body[0] != '[' or body[-1] != ']':
            raise ValueError(f"unexpected clause line: {line!r}")
        body = body[1:-1].strip()
        tail, head = set([]), set([])
        tautology = False
        for element in (body.split(", ") if body else []):
            element = element.strip()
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
        with open(file, 'r') as f:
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
        with open(path_ont, 'w') as f:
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
        with open(path_sig, 'w') as f1:
            f1.write("concepts [\n")
            for c in sorted(str(c) for c in sig_c):
                f1.write(c + '\n')
            f1.write("]\nroles [\n")
            for r in sorted(sig_r):
                f1.write("" + r + '\n')
            f1.write(']')

        if os.path.exists(path_module):
            os.remove(path_module)
        run_java([LOCALITY_JAR, "--ontology", path_ont, "--sig", path_sig, "--output", path_module])

        # load_locality_module
        Pe_star = set([])
        with open(path_module, 'r') as f:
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
        if not self.has_node(D):
            self.D2CD[D] = ("owl:Thing", 1)
            return "owl:Thing", 1

        if D in self.D2CD:
            return self.D2CD[D][0], self.D2CD[D][1]

        list_conjunctions, len_CD = [], 0
        edgesFromD = self.get_forward_star(D)
        for e_id in edgesFromD:
            list_disjunctions = []
            head = self.get_hyperedge_head(e_id)
            tail = self.get_hyperedge_tail(e_id)

            # include \neg A if A is in head of e and A is not a definer
            for n in tail:
                if n != D and n != 0:
                    assert isinstance(n, int)
                    list_disjunctions.append(f"(not <{self.id2concept[n]}>)")
                    len_CD += 1

            # include all node in tail
            for n in head:
                if isinstance(n, int):
                    # n is an atomic concept
                    if n != -1:
                        list_disjunctions.append(f"<{self.id2concept[n]}>")
                        len_CD += 1
                else:
                    # n is Qr.D_next
                    assert isinstance(n, frozenset)
                    D_next, r = self.get_role_and_definer(n)
                    CD_next, len_CD_next = self.unfold_D(D_next)
                    len_CD += len_CD_next + 1
                    if 'E' in n:
                        list_disjunctions.append(f"(some <{self.role_name(r)}> {CD_next})")
                    else:
                        assert 'A' in n
                        list_disjunctions.append(f"(all <{self.role_name(r)}> {CD_next})")

            # record the disjunction corresponding to edge e
            if len(list_disjunctions) == 0:
                # the clause is \neg D (i.e. D \sqsubseteq \bot): C_D is unsatisfiable
                disjunction_e = "owl:Nothing"
                len_CD += 1
            elif len(list_disjunctions) == 1:
                disjunction_e = list_disjunctions[0]
            else:
                disjunction_e = f"(or {' '.join(list_disjunctions)})"

            list_conjunctions.append(disjunction_e)

        if "owl:Nothing" in list_conjunctions:
            list_conjunctions = ["owl:Nothing"]
        list_conjunctions.sort()
        if len(list_conjunctions) == 0:
            CD = "owl:Thing"
            len_CD = 1
        elif len(list_conjunctions) == 1:
            CD = list_conjunctions[0]
        else:
            CD = f"(and {' '.join(list_conjunctions)})"

        self.D2CD[D] = (CD, len_CD)
        assert len_CD >= 1
        log("D and C_D:", D, CD, len_CD)
        return CD, len_CD

    def getedgelength(self, e_id):
        len_e = 0

        # compute length of head
        for n in self.get_hyperedge_head(e_id):
            if isinstance(n, str):
                # n is a definer
                assert n[0] != 'D'
                len_e += len(n.split('<')) - 1
                if "owl:Nothing" in n:
                    len_e += 1
                if "owl:Thing" in n:
                    len_e += 1
            elif isinstance(n, frozenset):
                len_e += 1
                definer, _ = self.get_role_and_definer(n)
                assert self.D2CD[definer][1] >= 1
                len_e += self.D2CD[definer][1]
            else:
                # n is an atomic concept
                len_e += 1

        # compute length of tail
        for n in self.get_hyperedge_tail(e_id):
            if isinstance(n, int):
                # n is atomic concept
                len_e += 1
            elif isinstance(n, str):
                # n is concept generated by D-prop
                if n[0] == 'D':
                    assert self.D2CD[n][1] >= 1
                    len_e += self.D2CD[n][1]
                else:
                    len_e += len(n.split('<')) - 1
            else:
                # n is Qr.D_next
                D, _ = self.get_role_and_definer(n)
                assert self.D2CD[D][1] >= 1
                len_e += self.D2CD[D][1] + 1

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
