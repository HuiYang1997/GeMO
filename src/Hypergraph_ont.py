import copy

from halp.directed_hypergraph import DirectedHypergraph
from queue import Queue
from itertools import product
from src.tools import unfold, trans_back
import os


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

        self.sig_r = set([])
        self.sig_c = set([])
        self.current_r = set([])

        self.D2CD = {}  # C : [C_D, len(C_D)]

        self.axiom2e_id = {}

        # record the partial order of D
        # { D: [D1,...]}, D1 \prec D
        self.D_order = {}

    def get_concept_id(self, concept):
        # we assign each concept that is not a definer an id
        if concept[:2] == "_D":
            return concept[1:]
        elif concept not in self.concepts2id:
            self.concepts2id[concept] = self.concept_id
            self.concept_id += 1

        return self.concepts2id[concept]

    def load_one_line(self, line):
        # Transform a clause to a hyperedge
        tail, head = set([]), set([])
        line_list = line[1:-2].split(", ")
        for element in line_list:
            element = element.strip()
            if element[0] == "-":
                flag_neg = True
            else:
                assert element[0] == "+"
                flag_neg = False

            if element[1] in {'E', 'A'}:
                assert not flag_neg
                D_ind = element.rindex('D')
                D = element[D_ind:]
                r = element[2:D_ind - 2]

                self.roles.add(r)
                QrD = frozenset([element[1], r, D])
                head.add(QrD)
                if D in self.D2QrD:
                    self.D2QrD[D].add(QrD)
                else:
                    self.D2QrD[D] = {QrD}
            else:
                concept = element[1:]
                c_id = self.get_concept_id(concept)
                if flag_neg:
                    tail.add(c_id)
                else:
                    head.add(c_id)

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

    def load(self, file):
        # creat the hypergraph of ontology from clauses
        with open(file, 'r') as f:
            data = f.readlines()
            for line in data:
                tail, head = self.load_one_line(line)
                if not tail & head:
                    # ignore tautology
                    self.add_hyperedge(tail, head)
                    self.update_D_order(tail, head)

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
                                    assert n in self.D2QrD
                                    for QrD in self.D2QrD[n]:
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
                    # print(head_nodes, tail_nodes)

                    if tail_nodes.issubset(visited_nodes_no_D):
                        # print('add')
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
        # print(axiom, result)
        # return result

    def edges2axiom(self, e_id, type):
        # compute C in LHS
        tail = self.get_hyperedge_tail(e_id)
        if 0 in tail:
            left_C = 'owl:Thing'
        else:
            if type == 'idForm':
                tail_list = [str(n) for n in tail]
            else:
                tail_list = [self.id2concept[n] for n in tail if isinstance(n, int)]
                if type == 'gmStar':
                    tail_list += [self.D2CD[n][0] for n in tail if isinstance(n, str) and n[0] == 'D']
                    tail_list += [n for n in tail if isinstance(n, str) and n[0] != 'D']
                else:
                    tail_list += [str(n) for n in tail if not isinstance(n, int)]

            tail_sorted = sorted(tail_list, reverse=False)
            assert tail_sorted
            if len(tail_sorted) == 1:
                if tail_sorted[0][0] == "(" or tail_sorted[0][0] == "<":
                    left_C = f"{tail_sorted[0]}"
                else:
                    left_C = f"<{tail_sorted[0]}>"

            else:
                assert len(tail_sorted) > 1
                left_C = f"(and <{'> <'.join(tail_sorted)}>)"

        # compute C in RHS
        right_C_list_0, right_C_list_1, right_C_list_2 = [], [], []
        head = self.get_hyperedge_head(e_id)
        if -1 in head:
            right_C = 'owl:Nothing'
        else:
            for n in head:
                if isinstance(n, frozenset):
                    D, r = self.get_role_and_definer(n)
                    # D = D.replace('D', '0')
                    if 'E' in n:
                        if type == 'gmStar':
                            right_C_list_0.append(f"(some <{r}> <{self.D2CD[D][0]}>)")
                        else:
                            right_C_list_0.append(f"(some <{r}> <{D}>)")
                    else:
                        if type == 'gmStar':
                            right_C_list_1.append(f"(all <{r}> <{self.D2CD[D][0]}>)")
                        else:
                            right_C_list_1.append(f"(all <{r}> <{D}>)")
                elif isinstance(n, int):
                    if type == 'idForm':
                        right_C_list_2.append(f'<{str(n)}>')
                    else:
                        right_C_list_2.append(f'<{self.id2concept[n]}>')
                else:
                    assert isinstance(n, str)
                    if n[0] == "(" or n[0] == "<":
                        right_C_list_2.append(n)
                    else:
                        right_C_list_2.append(f"<{n}>")

            right_C_list_0.sort(reverse=False, key=lambda x: x.replace("<", "").replace(">", ""))
            right_C_list_1.sort(reverse=False, key=lambda x: x.replace("<", "").replace(">", ""))
            right_C_list_2.sort(reverse=False, key=lambda x: x.replace("<", "").replace(">", ""))
            right_C_list = right_C_list_2 + right_C_list_0 + right_C_list_1

            if len(right_C_list) == 0:
                right_C = "owl:Thing"
            elif len(right_C_list) == 1:
                right_C = f"{right_C_list[0]}"
            else:
                right_C = f"(or {' '.join(right_C_list)})"

        return trans_back(f"(implies {left_C} {right_C})")

    def hypergraph2ont(self, path_ont=None, type='idForm'):
        if not path_ont:
            path_ont = "locality_module/current_ont.owl"

        with open(path_ont, 'w') as f:
            f.write("Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n"
                    "Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n"
                    "Prefix(xml:=<http://www.w3.org/XML/1998/namespace>)\n"
                    "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n"
                    "Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n"
                    "\nOntology(\n")
            for e_id in self.get_hyperedge_id_set():
                axiom_e = self.edges2axiom(e_id, type)
                self.axiom2e_id[self.axioms2tuple(axiom_e)] = e_id
                f.write(axiom_e + '\n')
            f.write(')')
        return

    def star_module(self, sig_r, sig_c):
        path_ont = "locality_module/current_ont.owl"
        path_module = "locality_module/module"
        path_sig = 'locality_module/sig'

        if not os.path.exists(path_ont):
            self.hypergraph2ont(path_ont)

        # write signature
        with open(path_sig, 'w') as f1:
            f1.write("concepts[\n")
            for c in sig_c:
                f1.write(str(c) + '\n')
            f1.write(']\nroles[\n')
            for r in sig_r:
                f1.write("" + r + '\n')
            f1.write(']')

        command = f"java -jar locality_module/locality-module.jar --ontology {path_ont} --sig {path_sig} --output {path_module}"
        os.system(command)

        # load_locality_module
        Pe_star = set([])
        with open(path_module, 'r') as f:
            for line in f.readlines():
                Pe_star.add(self.axiom2e_id[self.axioms2tuple(line[:-1])])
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
                    list_disjunctions.append(f"(not {self.id2concept[n]})")
                    len_CD += 1

            # include all node in tail
            for n in head:
                if isinstance(n, int):
                    # n is an atomic concept
                    if n != -1:
                        list_disjunctions.append(f"{self.id2concept[n]}")
                        len_CD += 1
                else:
                    # n is Qr.D_next
                    assert isinstance(n, frozenset)
                    D_next, r = self.get_role_and_definer(n)
                    CD_next, len_CD_next = self.unfold_D(D_next)
                    len_CD += len_CD_next + 1
                    if 'E' in n:
                        list_disjunctions.append(f"(some {r} {CD_next})")
                    else:
                        assert 'A' in n
                        list_disjunctions.append(f"(all {r} {CD_next})")

            # record the disjunction corresponding to edge e
            if len(list_disjunctions) == 0:
                continue
            elif len(list_disjunctions) == 1:
                disjunction_e = list_disjunctions[0]
            else:
                disjunction_e = f"(or {' '.join(list_disjunctions)})"

            list_conjunctions.append(disjunction_e)

        if len(list_conjunctions) == 0:
            CD = "owl:Thing"
            len_CD = 1
        elif len(list_conjunctions) == 1:
            CD = list_conjunctions[0]
        else:
            CD = f"(and {' '.join(list_conjunctions)})"

        self.D2CD[D] = (CD, len_CD)
        assert len_CD >= 1
        print("D and C_D:", D, CD, len_CD)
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
                assert self.D2CD[n][1] >= 1
                len_e += self.D2QrD[D][1] + 1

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
                print(self.get_hyperedge_attributes(e_id))
                assert len(definerInTail)==1
                continue
            len_dm += 1
            len_e_id = self.getedgelength(e_id)
            # print("length:", len_e_id, self.get_hyperedge_attributes(e_id))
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
            # print("length:", len_e_id, self.get_hyperedge_attributes(e_id))
            if len_e_id > max_length:
                max_length = len_e_id
            sumLenEdge += len_e_id

        return len(edges), sumLenEdge, max_length
