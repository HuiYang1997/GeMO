# from halp.directed_hypergraph import DirectedHypergraph
import copy

from .hypergraph_ont import Hypergraph_ont
from itertools import product
from func_timeout import func_set_timeout
from .horn_encoding import horn_encoding
from .tools import log


def replace(l1, l2, A):
    result = []

    for C1, C2 in product(l1, l2):
        new_C = {a.replace(A, C1) for a in C2 if a != A}
        if A in C2:
            new_C.update(C1)

        result.append(frozenset(new_C))
    return result


class subH(Hypergraph_ont):
    def __init__(self, horn_ENCODE=None, type='sub'):
        super().__init__()
        self.r_appeared = set([])
        self.initial_size = 0
        self.nodes2degree = {}

        self.type = type

        self.horn_coding = horn_encoding()
        if horn_ENCODE:
            self.horn_coding.answer_literals = copy.deepcopy(horn_ENCODE.answer_literals)
            self.horn_coding.clauses = copy.deepcopy(horn_ENCODE.clauses)

    def renew_degree(self, nodes):
        for n in nodes:
            if n in self.nodes2degree:
                if self.has_node(n):
                    self.nodes2degree[n] = len(self.get_forward_star(n)) * len(self.get_backward_star(n))
                else:
                    del self.nodes2degree[n]
        return

    # def star_module(self, signature_c, available_edges_star):
    #     l_original = len(available_edges_star)
    #
    #     while True:
    #         available_edges_star = self.traverse_forward(signature_c, available_edges_star)
    #         if not available_edges_star:
    #             return available_edges_star
    #         available_edges_star = self.traverse_backward(signature_c, available_edges_star)
    #         l_new = len(available_edges_star)
    #         assert l_new <= l_original
    #         if l_new == l_original or l_new == 0:
    #             break
    #         l_original = l_new
    #
    #     return available_edges_star

    def get_minimal_nodes(self):
        # return key of self.nodes2degree with the smallest value
        return min(self.nodes2degree, key=self.nodes2degree.get)

    def combine_two_edge_by_A(self, e_b, e_f, A):
        # apply A-rule for A with two clauses corresponding to hyperedge e_b, e_f
        new_edges = set([])
        nodes_to_renew = set([])

        tail_b = self.get_hyperedge_tail(e_b)
        if tail_b != {0}:
            new_tail = copy.deepcopy(tail_b)
        else:
            new_tail = set([])

        tail_f = self.get_hyperedge_tail(e_f)
        assert tail_f != {0}
        new_tail.update(tail_f)
        new_tail.remove(A)
        nodes_to_renew.update(new_tail)
        if not new_tail:
            new_tail = {0}



        new_head = self.get_hyperedge_head(e_f)
        # assert A not in new_head
        new_head.update(self.get_hyperedge_head(e_b))
        new_head.remove(A)
        if -1 in new_head and len(new_head) > 1:
            new_head.remove(-1)
        # if not new_head:
        #     new_head = {-1}

        nodes_to_renew.update(new_head)

        if new_head & new_tail:
            log(self.get_hyperedge_attributes(e_b), self.get_hyperedge_attributes(e_f))
            log("trivial loop generated", new_tail, new_head)
        else:
            if not self.has_hyperedge(new_tail, new_head):
                log(self.get_hyperedge_attributes(e_f), self.get_hyperedge_attributes(e_b))
                self.add_hyperedge(new_tail, new_head)
                assert new_tail
                new_id = self.get_hyperedge_id(new_tail, new_head)
                new_edges.add(new_id)
                log("new edge", new_id, new_tail, new_head)

                # record and Horn-encode resolution process
                pre_edges = [f"{self.type}:{e_b}", f"{self.type}:{e_f}"]
                con = f"{self.type}:{new_id}"
                self.horn_coding.add_inferences(pre_edges, con)
            else:
                log('already generated')

        return nodes_to_renew, new_edges

    def forget_one(self, A, orginalEdges, avaliableEdges):
        # forget one node A
        e_forward = set(self.get_forward_star(A))
        e_backward = set(self.get_backward_star(A))

        new_edges = set([])

        for e_f, e_b in product(e_forward, e_backward):
            if e_f == e_b:
                log("trivial loop:")
                log(A, self.get_hyperedge_attributes(e_f), self.get_hyperedge_attributes(e_b))
                continue

            # resolution ==> build new edge from e_b, e_f
            new_edges_A, _ = self.combine_two_edge_by_A(e_b, e_f, A)
            new_edges.update(new_edges_A)

        return new_edges

    @func_set_timeout(10)
    def deleteRedundantEdges(self):
        list_signature = list(self.get_node_set())
        list_signature.sort(key=lambda x:  len(self.get_forward_star(x)) if self.has_node(x) else 0)
        for n in list_signature:
            #log('forgetting:', n)
            if self.has_node(n):
                edgesBContain_n = set(self.get_forward_star(n))
                #log(edgesBContain_n)
                if len(edgesBContain_n) > 1:
                    self.filter_redundancy_new(edgesBContain_n)
        return

    @func_set_timeout(600)
    def forget_new(self, orginalEdges, signature_c):
        # forget all concepts except definer and \perp
        assert signature_c

        # forget all nodes that are not definers or in signature or signature
        nodes_list = [n for n in self.get_node_set() if isinstance(n, int)
                      and n != -1 and n != 0 and (n not in signature_c)]

        nodes_list.sort(key=lambda x: len(self.get_backward_star(x)) * len(self.get_forward_star(x)))

        self.nodes2forget = tuple(nodes_list)
        log("nodes to forget", self.nodes2forget)
        avaliable_egdes = orginalEdges
        for n in self.nodes2forget:
            assert n not in signature_c
            #log('forget :', n)
            self.forget_one(n, orginalEdges, avaliable_egdes)
            self.remove_node(n)

        self.deleteRedundantEdges()
        # #
        # list_signature = list(self.get_node_set())
        # list_signature.sort(key=lambda x:  len(self.get_forward_star(x)) if self.has_node(x) else 0)
        # for n in list_signature:
        #     #print('forgetting:', n)
        #     if self.has_node(n):
        #         edgesBContain_n = set(self.get_forward_star(n))
        #         #print(edgesBContain_n)
        #         if len(edgesBContain_n) > 1:
        #             self.filter_redundancy_new(edgesBContain_n)

        # list_signature.sort()
        # edge2delete = set([])
        # while True:
        #     flag_new = False
        #     for n in list_signature:
        #         log('forgetting:', n)
        #         if self.has_node(n):
        #             edgesBContain_n = set(self.get_forward_star(n))
        #             log(edgesBContain_n)
        #             if len(edgesBContain_n) > 1:
        #                 self.filter_redundancy_new(edgesBContain_n)
        #                 # edge2delete.update(self.filter_redundancy_new(edgesContain_n))
        #
        #             # edgesFContain_n = set(self.get_forward_star(n))
        #             # if len(edgesFContain_n) > 1:
        #             #     if self.filter_redundancy_new(edgesFContain_n):
        #             #         flag_new = True
        #             # edge2delete.update(self.filter_redundancy_new(edgesContain_n))
        #
        #     # self.remove_hyperedges(edge2delete)
        #     if not flag_new:
        #         break
        #
        # self.writeours('resultOfAres1.txt')

        return

    def check(self):
        for n in self.get_node_set():
            if isinstance(n, frozenset):
                assert len(n) == 3
                assert 'E' in n or 'A' in n
                assert len({d for d in n if isinstance(d, str) and d[0] == 'D'}) == 1

    def writeours(self, file_name, delim=',', sep='\t'):
        """Write a directed hypergraph to a file, where nodes are
        represented as strings.
        Each column is separated by "sep", and the individual
        tail nodes and head nodes are delimited by "delim".
        The header line is currently ignored, but columns should be of
        the format:
        tailnode1[delim]..tailnodeM[sep]headnode1[delim]..headnodeN[sep]weight

        As a concrete example, an arbitrary line with delim=',' and
        sep='    ' (4 spaces) may look like:
        ::

            x1,x2    x3,x4,x5    12

        which defines a hyperedge of weight 12 from a tail set containing
        nodes "x1" and "x2" to a head set containing nodes "x3", "x4", and "x5"

        """
        out_file = open(file_name, 'w')

        # write first header line
        out_file.write("tail" + sep + "head" + sep + "weight\n")

        for hyperedge_id in self.get_hyperedge_id_set():
            line = ""
            # Write each tail node to the line, separated by delim
            for tail_node in self.get_hyperedge_tail(hyperedge_id):
                if isinstance(tail_node, frozenset):
                    line += "-".join(sorted([i for i in tail_node])) + delim
                else:
                    line += str(tail_node) + delim
            # Remove last (extra) delim
            line = line[:-1]

            # Add sep between columns
            line += sep

            # Write each head node to the line, separated by delim
            for head_node in self.get_hyperedge_head(hyperedge_id):
                if isinstance(head_node, frozenset):
                    line += "-".join(sorted([i for i in head_node])) + delim
                else:
                    line += str(head_node) + delim
            # Remove last (extra) delim
            line = line[:-1]

            # Write the weight to the line and end the line
            line += sep + str(self.get_hyperedge_weight(hyperedge_id)) + "\n"

            out_file.write(line)

        out_file.close()

    @func_set_timeout(600)
    def forget_new_0(self, orginalEdges, signature_c):
        # restricted to edges in the original ontology and do not contain literal of the form QrA
        new_edges = copy.deepcopy(orginalEdges)

        while new_edges:
            # first resolution over A
            new_edges_next = self.forget_one_edge(new_edges, orginalEdges, signature_c)

            # # only care about edges of the form C\sqsubseteq \bot
            # new_edges = new_edges_next.intersection(self.get_backward_star(-1))
            new_edges = new_edges_next
        return

    def forget_one_edge(self, new_edges, originalEdges, signature_c):
        updated_edges = set([])
        processed_pairs = set([])

        while new_edges:
            new_edges_next = set([])
            for e in new_edges:
                # apply A-rule for concept names in tail of e
                e_tail = set(self.get_hyperedge_tail(e)) - signature_c

                for n in e_tail:
                    if isinstance(n, str) or n == 0:
                        # ignore definers and top
                        continue

                    for e_b in set(self.get_backward_star(n)) & originalEdges:
                        if f"{e_b}+{e}" not in processed_pairs:
                            _, new_edges = self.combine_two_edge_by_A(e_b, e, n)
                            processed_pairs.add(f"{e_b}+{e}")
                            new_edges_next.update(new_edges)

                # apply A-rule for concept names in head of e
                for n in self.get_hyperedge_head(e):
                    if isinstance(n, int) and n != -1:
                        for e_b in self.get_forward_star(n) & originalEdges:
                            if f"{e}+{e_b}" not in processed_pairs:
                                _, new_edges = self.combine_two_edge_by_A(e, e_b, n)
                                processed_pairs.add(f"{e}+{e_b}")
                                new_edges_next.update(new_edges)

            updated_edges.update(new_edges_next)
            new_edges = new_edges_next

        return updated_edges

    @func_set_timeout(600)
    def forget(self, signature_c=None):
        # forget all concepts except definer and \perp

        # initialize self.nodes2degree
        if signature_c is None:
            signature_c = set([])

        # forget all nodes that are not definers or in signature or signature
        self.nodes2degree = {n: len(self.get_forward_star(n)) * len(self.get_backward_star(n)) for n in
                             self.node_iterator() if isinstance(n, int) and n != -1 and n != 0 and n not in signature_c}

        # forget all nodes with degree 0
        nodes_to_delete = set()
        for A in self.nodes2degree:
            if self.nodes2degree[A] == 0:
                self.forget_one(A)
                nodes_to_delete.add(A)

        for A in nodes_to_delete:
            del self.nodes2degree[A]

        # forget rest nodes
        log('node_to_forget:', len(self.nodes2degree.keys()))
        while self.nodes2degree:
            assert -1 not in self.nodes2degree
            A = self.get_minimal_nodes()

            # filter redundant edges
            backward_A = self.get_backward_star(A)
            if len(backward_A) > 5:
                self.filter_redundancy(backward_A)
            forward_A = self.get_forward_star(A)
            if len(forward_A) > 5:
                self.filter_redundancy(forward_A)

            self.forget_one(A)
            if A in self.nodes2degree:
                del self.nodes2degree[A]

        return

    def filter_redundancy(self, set_e):
        # delete redundant hyperedges (i.e., it is a strict super set of another edges)
        set_e = list(set_e)
        set_e.sort(key=lambda x: len(self.get_hyperedge_head(x)))
        delete_ind = set([])
        for i in range(len(set_e)):
            e_i = set_e[i]
            for j in range(i):
                if j not in delete_ind:
                    e_j = set_e[j]
                    if self.smaller(e_i, e_j):
                        delete_ind.add(j)

        for ind in delete_ind:
            self.remove_hyperedge(set_e[ind])
        return

    def filter_redundancy_new(self, setEdges):
        # delete redundant hyperedges (i.e., it is a strict super set of another edges)
        set_e = list(setEdges)
        set_e.sort(key=lambda x:
        (
            len(self.get_hyperedge_tail(x)),
            len(set(self.get_hyperedge_head(x)).difference({-1}))
        )
                   )
        # set_e.sort()
        delete_ind = set([])
        for i in range(1, len(set_e)):
            e_i = set_e[i]
            for j in range(i):
                if j not in delete_ind:
                    e_j = set_e[j]
                    if self.smaller(e_j, e_i):
                        #log(self.get_hyperedge_attributes(e_j), self.get_hyperedge_attributes(e_i))
                        delete_ind.add(i)

        for ind in delete_ind:
            self.remove_hyperedge(set_e[ind])

        return False


    def smaller(self, e1, e2):
        # determine whether hyperedges e1 is a subset of e2
        tail1, tail2 = set(self.get_hyperedge_tail(e1)), set(self.get_hyperedge_tail(e2))
        assert len(tail1) <= len(tail2)
        if tail1.issubset(tail2) or 0 in tail1:
            head1, head2 = set(self.get_hyperedge_head(e1)), set(self.get_hyperedge_head(e2))
            if head1.issubset(head2) or -1 in head1:
                # record the derivation of e2 from e_1 as inference
                self.horn_coding.add_inferences([f"{self.type}:{e1}"], f"{self.type}:{e2}")
                return True

        return False

    def r_Res_one_turn_forall(self, e):
        # apply r-Res rule for conjunctD as tail of e
        updated_edges = set([])
        e_tail = list(self.get_hyperedge_tail(e))
        if not {n for n in e_tail if isinstance(n, int)}:
            # ignore case edge e in not of the form D_1 \sqcap \cdots \sqcap  Dn \sqsubseteq \bot
            return updated_edges

        allDefiners = {n for n in self.get_node_set() if isinstance(n, str)}

        for r in self.r_appeared - self.sig_r:
            candidate_edges_r, list_nodes_r = [], []
            for j in range(len(e_tail)):
                n_j = frozenset(['A', r, e_tail[j]])
                if self.has_node(n_j):
                    candidate_edges_r.append(list(self.get_backward_star(n_j)))
                    list_nodes_r.append(n_j)
                else:
                    break
            else:
                definerUnderForall_r = {n for n in allDefiners if self.has_node(frozenset(['E', r, n]))}
                eHasExistDef = set([])
                for nDef in definerUnderForall_r:
                    nExistDef = frozenset(['E', r, nDef])
                    eHasExistDef.update(self.get_backward_star(nExistDef))

                for edges_list in product(*candidate_edges_r):
                    if len(edges_list) != len(set(edges_list)):
                        # we do not allow repeat edges in edge_list
                        log('repeat edges appear :', edges_list)
                        continue

                    for eExistDef in eHasExistDef - set(edges_list):
                        new_tail = self.get_hyperedge_tail(eExistDef)
                        new_head = {n for n in self.get_hyperedge_head(eExistDef) if
                                    not isinstance(n, frozenset) or (r not in n and 'E' not in n)}
                        pre_edges = [f"{self.type}:{eExistDef}"]
                        for k in range(len(edges_list)):
                            # record resolution process (the premise set)
                            tail_k, head_k_o = self.get_hyperedge_tail(edges_list[k]), self.get_hyperedge_head(
                                edges_list[k])
                            pre_edges.append(f"{self.type}:{edges_list[k]}")

                            new_tail.update(tail_k)
                            head_k = set(head_k_o)
                            head_k.remove(list_nodes_r[k])
                            new_head.update(head_k)

                        if not self.has_hyperedge(new_tail, new_head):
                            assert not new_tail & new_head
                            self.add_hyperedge(new_tail, new_head)
                            con = self.get_hyperedge_id(new_tail, new_head)
                            updated_edges.add(con)

                            # horn encoding the resolution process
                            con_record = f"{self.type}:{con}"
                            self.horn_coding.add_inferences(pre_edges, con_record)

        return updated_edges

    def r_Res_one_turn(self, e):
        # apply r-Res rule for conjunctD as tail of e
        updated_edges = set([])
        e_tail = list(self.get_hyperedge_tail(e))
        if not {n for n in e_tail if isinstance(n, int)}:
            # ignore case edge e in not of the form D_1 \sqcap \cdots \sqcap  Dn \sqsubseteq \bot
            return updated_edges

        for r in self.r_appeared - self.sig_r:
            for i in range(len(e_tail)):
                n_i = frozenset(['E', r, e_tail[i]])
                if self.has_node(n_i):
                    candidate_edges, list_nodes = [list(self.get_backward_star(n_i))], [n_i]
                    for j in range(len(e_tail)):
                        if j != i:
                            n_j = frozenset(['A', r, e_tail[j]])
                            if self.has_node(n_j):
                                candidate_edges.append(list(self.get_backward_star(n_j)))
                                list_nodes.append(n_j)
                            else:
                                break
                    else:
                        for edges_list in product(*candidate_edges):
                            if len(edges_list) != len(set(edges_list)):
                                # we do not allow repeat edges in edge_list
                                log('repeat edges appear :', edges_list)
                                continue
                            new_tail, new_head = set([]), set([])
                            pre_edges = []
                            for k in range(len(edges_list)):
                                # record resolution process (the premise set)
                                tail_k, head_k_o = self.get_hyperedge_tail(edges_list[k]), self.get_hyperedge_head(
                                    edges_list[k])
                                pre_edges.append(f"{self.type}:{edges_list[k]}")

                                if tail_k:
                                    new_tail.update(tail_k)
                                head_k = set(head_k_o)
                                head_k.remove(list_nodes[k])
                                new_head.update(head_k)

                            if not new_tail:
                                new_tail = {0}

                            if not self.has_hyperedge(new_tail, new_head):
                                assert not new_tail & new_head
                                self.add_hyperedge(new_tail, new_head)
                                con = self.get_hyperedge_id(new_tail, new_head)
                                updated_edges.add(con)

                                # horn encoding the resolution process
                                con_record = f"{self.type}:{con}"
                                self.horn_coding.add_inferences(pre_edges, con_record)

        return updated_edges

    def apply_D_rule(self, list_nodes, candidate_edges):
        updated_edges = set([])
        for edges_list in product(*candidate_edges):
            if len(edges_list) != len(set(edges_list)):
                # we do not allow repeat edges in edge_list
                log('repeat edges appear :', edges_list)
                continue
            new_tail, new_head = set([]), set([])
            pre_edges = []
            for k in range(len(edges_list)):
                # record resolution process (the premise set)
                tail_k, head_k_o = self.get_hyperedge_tail(edges_list[k]), self.get_hyperedge_head(
                    edges_list[k])
                pre_edges.append(f'{self.type}:{edges_list[k]}')
                # pre_edges.append(tuple([frozenset(tail_k), frozenset(head_k_o)]))

                new_tail.update(tail_k)
                head_k = set(head_k_o)
                head_k.remove(list_nodes[k])
                new_head.update(head_k)

            if not self.has_hyperedge(new_tail, new_head):
                assert new_tail
                self.add_hyperedge(new_tail, new_head)
                new_edge_id = self.get_hyperedge_id(new_tail, new_head)
                updated_edges.add(new_edge_id)

                # horn encoding the resolution process
                # con = tuple([frozenset(new_tail), frozenset(new_head)])
                con = f'{self.type}:{new_edge_id}'
                self.horn_coding.add_inferences(pre_edges, con)
        return updated_edges

    def D_Elim_for_e(self, e, avaliable_r):
        # apply r-Res rule for conjunctD as tail of e
        updated_edges = set([])
        e_tail = list(self.get_hyperedge_tail(e))
        if not {n for n in e_tail if isinstance(n, int)}:
            # ignore case edge e in not of the form D_1 \sqcap \cdots \sqcap  Dn \sqsubseteq \bot
            return updated_edges

        for r in avaliable_r:
            # apply conjD-Elim for each role r in signature or r is non-forgettable
            for i in range(len(e_tail)):
                n_i = frozenset(['E', r, e_tail[i]])
                if self.has_node(n_i):
                    candidate_edges, list_nodes = [list(self.get_backward_star(n_i))], [n_i]
                    for j in range(len(e_tail)):
                        if j != i:
                            n_j = frozenset(['A', r, e_tail[j]])
                            if self.has_node(n_j):
                                candidate_edges.append(list(self.get_backward_star(n_j)))
                                list_nodes.append(n_j)
                            else:
                                break
                    else:
                        updated_edges.update(self.apply_D_rule(list_nodes, candidate_edges))

            candidate_edges_A, list_nodes_A = [], []
            for j in range(len(e_tail)):
                n_j = frozenset(['A', r, e_tail[j]])
                if self.has_node(n_j):
                    candidate_edges_A.append(list(self.get_backward_star(n_j)))
                    list_nodes_A.append(n_j)
                else:
                    break
            else:
                updated_edges.update(self.apply_D_rule(list_nodes_A, candidate_edges_A))

        return updated_edges

    @func_set_timeout(600)
    def r_Res(self, new_edges):
        # apply r-Res rule to a set of edges
        updated_edges = set([])

        # only care about edges of the form C\sqsubseteq \bot
        new_edges = new_edges.intersection(self.get_backward_star(-1))

        for e in new_edges:
            updated_edges.update(self.r_Res_one_turn(e))
            updated_edges.update(self.r_Res_one_turn_forall(e))
        return updated_edges

    def A_res(self, new_edges, type='start'):
        # apply D-Res rule to a set of edges
        updated_edges = set([])

        # ignore the case e has literal Qr.D
        new_edges_filter = {e for e in new_edges if not
        {n for n in self.get_hyperedge_head(e) if isinstance(n, frozenset)}
                            }

        for e in new_edges_filter:
            for n in self.get_hyperedge_tail(e):
                if isinstance(n, str):
                    # ignore definers
                    assert n[0] == 'D'
                    continue

                for e_b in self.get_backward_star(n):
                    _, new_edges = self.combine_two_edge_by_A(e_b, e, n)
                    updated_edges.update(new_edges)

        return updated_edges

    def filterEdges(self, edges):
        # ignore e has literal Qr.D
        new_edges = {e for e in edges if not
        {n for n in self.get_hyperedge_head(e) if isinstance(n, frozenset)}}

        # ignore e without definers in tail
        new_edges = {e for e in new_edges if {n for n in self.get_hyperedge_tail(e) if isinstance(n, str)}}

        return new_edges

    def A_res_new(self, new_edges, restrictedEdges):
        # todo
        new_edges = self.filterEdges(new_edges)

        updated_edges = set([])
        processed_pairs = set([])

        while new_edges:
            new_edges_next = set([])
            for e in new_edges:
                # apply A-rule for concept names in tail of e
                e_tail = self.get_hyperedge_tail(e)
                if not {n for n in self.get_hyperedge_head(e) if isinstance(n, str)}:
                    # ignore edges do not contain definers
                    continue

                for n in e_tail:
                    if isinstance(n, str):
                        # ignore definers
                        assert n[0] == 'D'
                        continue

                    for e_b in set(self.get_backward_star(n)) & restrictedEdges:
                        if f"{e_b}+{e}" not in processed_pairs:
                            _, new_edges = self.combine_two_edge_by_A(e_b, e, n)
                            processed_pairs.add(f"{e_b}+{e}")
                            new_edges_next.update(new_edges)

                # apply A-rule for concept names in head of e
                for n in self.get_hyperedge_head(e):
                    for e_b in self.get_forward_star(n) & restrictedEdges:
                        if f"{e}+{e_b}" not in processed_pairs:
                            _, new_edges = self.combine_two_edge_by_A(e, e_b, n)
                            processed_pairs.add(f"{e}+{e_b}")
                            new_edges_next.update(new_edges)

            new_edges_next = self.filterEdges(new_edges_next)
            updated_edges.update(new_edges_next)
            new_edges = new_edges_next

        return updated_edges

    def resolution(self, new_edges):
        # restricted to edges in the original ontology and do not contain literal of the form QrA
        restrictedEdges = frozenset(
            {e for e in new_edges if not {n for n in self.get_hyperedge_head(e) if isinstance(n, frozenset)}})

        while new_edges:
            # first resolution over A
            new_edges.update(self.A_res_new(new_edges, restrictedEdges))

            # next apply r-Res
            new_edges_next = self.r_Res(new_edges)

            # # only care about edges of the form C\sqsubseteq \bot
            # new_edges = new_edges_next.intersection(self.get_backward_star(-1))

            new_edges = new_edges_next
        return

    def add_hyperedges_with_horn_encoding(self, new_tail, new_head, pre_edges):
        if not self.has_hyperedge(new_tail, new_head):
            self.add_hyperedge(new_tail, new_head)
            new_edge_id = self.get_hyperedge_id(new_tail, new_head)
            # horn encoding the resolution process
            con = f"{self.type}:{new_edge_id}"
            self.horn_coding.add_inferences(pre_edges, con)
            return new_edge_id
        else:
            return None

    def D_res_one_conjointD(self, conjointD, conjunct_tail, Q='E'):
        # conjunctD (frozenset): the part \neg D_1 \sqcup ... D_1 \sqcup \neg D_n in the clause:
        #
        #                                 \neg D_1 \sqcup ... D_1 \sqcup \neg D_n \sqcup C;
        #
        # conjunct_tail (string): conjunction of all C of the form:
        #
        #                               \neg D_1' \sqcup ... \sqcup \neg D_m' \sqcup C,
        #
        #                           where {D_1',..., D_m'}\subseteq {D_1,..., D_n'}.
        updated_edges = set([])
        e_tail = list(conjointD)

        for r in self.r_appeared & self.sig_r:
            for i in range(len(e_tail)):
                n_i = frozenset([Q, r, e_tail[i]])
                if self.has_node(n_i):
                    candidate_edges, list_nodes = [list(self.get_backward_star(n_i))], [n_i]
                    for j in range(len(e_tail)):
                        if j != i:
                            n_j = frozenset(['A', r, e_tail[j]])
                            if self.has_node(n_j):
                                candidate_edges.append(list(self.get_backward_star(n_j)))
                                list_nodes.append(n_j)
                            else:
                                break
                    else:
                        for edges_list in product(*candidate_edges):
                            if len(edges_list) != len(set(edges_list)):
                                # we do not allow repeat edges in edge_list
                                log('repeat edges appear :', edges_list)
                                continue

                            new_tail, new_head = {f'({Q} <{self.role_name(r)}> {conjunct_tail})'}, set([])
                            pre_edges = []
                            for k in range(len(edges_list)):
                                # record resolution process (the premise set)
                                tail_k, head_k_o = self.get_hyperedge_tail(edges_list[k]), self.get_hyperedge_head(
                                    edges_list[k])
                                pre_edges.append(tuple([frozenset(tail_k), frozenset(head_k_o)]))

                                new_tail.update(tail_k)
                                head_k = set(head_k_o)
                                head_k.remove(list_nodes[k])
                                new_head.update(head_k)

                            new_edge_id = self.add_hyperedges_with_horn_encoding(new_tail, new_head, pre_edges)
                            if new_edge_id:
                                updated_edges.add(new_edge_id)

        return updated_edges

    def split_nodes(self, e_id, head=None, tail=None):
        # split node in hyperedge e_id to two part:
        #   (i) the set of definers;
        #   (ii) the disjoint concept of the rest part.
        if not head:
            head = self.get_hyperedge_head(e_id)

        setrest = set([])
        if head != {-1}:
            for n in head:
                if isinstance(n, str):
                    # n is not definer
                    assert n[0] != 'D'
                    setrest.add(n)
                else:
                    assert isinstance(n, int)
                    setrest.add(f"<{self.id2concept[n]}>")

        if not tail:
            tail = self.get_hyperedge_tail(e_id)

        setDefiners = set([])
        for n in tail:
            if isinstance(n, str):
                assert n[0] == 'D'
                setDefiners.add(n)
            else:
                assert isinstance(n, int)
                if n != 0:
                    setrest.add(f'(not <{self.id2concept[n]}>)')

        setrest = list(setrest)
        setrest.sort()
        if not setrest:
            return setDefiners, 'owl:Thing'
        elif len(setrest) == 1:
            return setDefiners, setrest[0]
        else:
            return setDefiners, f'(or {" ".join(setrest)})'

    def get_conjunct_tail(self, e_id, edges2splitForm):
        e_setD, set_counjunct = edges2splitForm[e_id][0], {edges2splitForm[e_id][1]}
        for new_e in edges2splitForm:
            if new_e != e_id:
                new_e_setD = edges2splitForm[new_e][0]
                if new_e_setD.issubset(e_setD):
                    set_counjunct.add(edges2splitForm[new_e][1])

        set_counjunct = list(set_counjunct)
        if len(set_counjunct) == 1:
            return set_counjunct[0]
        else:
            return f"(and {' '.join(set_counjunct)})"

    def D_res(self, new_edges, type='all'):
        # new_edges: id of hyperedges that do not contain positive definers
        edges2splitForm = {}
        for e_id in new_edges:
            edges2splitForm[e_id] = self.split_nodes(e_id)

        # apply D-Res rule exhaustively
        while new_edges:
            edges_update = set([])
            for e_id in new_edges:
                conjointD = edges2splitForm[e_id][1]
                edges_update.update(self.D_res_one_conjointD(e_id, conjointD, 'E'))
                edges_update.update(self.D_res_one_conjointD(e_id, conjointD, 'A'))

            next_new_edges = set([])
            for new_e_id in edges_update:
                split_result = self.split_nodes(new_e_id)
                if type == 'all':
                    # D-Res
                    if len(split_result[0]) > 1:
                        edges2splitForm[new_e_id] = split_result
                        next_new_edges.add(new_e_id)
                else:
                    assert type == 'one'
                    # D-Prop
                    if len(split_result[0]) == 1:
                        edges2splitForm[new_e_id] = split_result
                        next_new_edges.add(new_e_id)
            new_edges = next_new_edges
        return

    def get_conjunct_tail_for_one_D(self, D):
        if not self.has_node(D):
            return "owl:Thing", []

        edgesWithNegD = self.get_forward_star(D)
        if not edgesWithNegD:
            return "owl:Thing", []

        set_counjunct = []
        list_edges = []
        for e_id in edgesWithNegD:
            tail_e =self.get_hyperedge_tail(e_id)
            log(self.get_hyperedge_attributes(e_id))
            assert tail_e == {0} or 0 not in tail_e
            head_e = self.get_hyperedge_head(e_id)
            definersInHead = {self.get_role_and_definer(n)[0] for n in head_e if isinstance(n, frozenset)}
            # log(self.get_hyperedge_attributes(e_id))
            # log("definersInhead:", definersInHead)
            if definersInHead:
                # we do not propogate on edges with literal QrD
                # it is saved for next iteration
                return False, definersInHead

            e_setD, e_disjunct_rest = self.split_nodes(e_id)
            # log("conjunct and tail of D", D, head_e, e_setD)
            if len(e_setD) == 1:
                set_counjunct.append(e_disjunct_rest)
                list_edges.append(f"{self.type}:{e_id}")
            else:
                log(self.get_hyperedge_attributes(e_id))
                return None, None

        set_counjunct.sort()
        assert set_counjunct
        if len(set_counjunct) == 1:
            return set_counjunct[0], list_edges
        else:
            return f"(and {' '.join(set_counjunct)})", list_edges

    def D_prop_one_D(self, D, conjunct_tail, edgesGenerateConjunctTail):
        # conjunct_tail (string): conjunction of all C of the form:  \neg D  \sqcup C,

        # first delete all tautology coursed by replacing D to \top in Ar.D
        if not self.has_node(D):
            for r in self.sig_r:
                ArD = frozenset(['A', r, D])
                if self.has_node(ArD):
                    # replacing D to \top in Ar.D create tautology, which can be deleted directly
                    self.remove_node(ArD)

        for r in self.sig_r:
            ErD = frozenset(['E', r, D])
            ArD = frozenset(['A', r, D])

            # obtain all edges with node Qr.D
            edgesQrD = set([])

            if self.has_node(ArD):
                edgesQrD.update(self.get_backward_star(ArD))

            if self.has_node(ErD):
                edgesQrD.update(self.get_backward_star(ErD))

            log('edges:', edgesQrD)

            # replace all positive D to conjunct_tail)
            for e_id in edgesQrD:
                tail = self.get_hyperedge_tail(e_id)
                head = self.get_hyperedge_head(e_id)

                new_head = []
                for n in head:
                    if isinstance(n, frozenset) and D in n:
                        r = self.get_role(n)
                        if 'E' in n:
                            new_n = f"(some <{self.role_name(r)}> {conjunct_tail})"
                        else:
                            assert 'A' in n
                            if conjunct_tail == 'owl:Thing':
                                new_n = 'owl:Thing'
                            else:
                                new_n = f"(all <{self.role_name(r)}> {conjunct_tail})"
                        new_head.append(new_n)
                    else:
                        new_head.append(n)

                if "owl:Thing" in new_head:
                    # ignore tautology
                    self.remove_hyperedge(e_id)
                    continue



                assert tail

                # ignore trivial edges
                pre_edges = edgesGenerateConjunctTail + [f"{self.type}:{e_id}"]
                new_edge_id = self.add_hyperedges_with_horn_encoding(tail, new_head, pre_edges)
                log('add new edge:', new_edge_id, tail, new_head)
                # if new_edge_id:
                #     if len({1 for n in new_head if isinstance(n, frozenset)}) == 0:
                #         list_DinTail = [n for n in tail if isinstance(n, str)]
                #         if len(list_DinTail) == 1:
                #             # record new definers that are unique negative literal in the new generated axiom(edge)
                #             updated_definers.add(list_DinTail[0])

                self.remove_hyperedge(e_id)

        # remove all edges has definer D
        if self.has_node(D):
            self.remove_node(D)

        return

    def D_prop(self, definerCandidates):
        # new_edges: definers to be applied D_prop rule

        # apply D-Prop rule exhaustively
        processed_candidate = set([])
        invalid_candidate = set([])
        definers2OtherDefinersInHead = {}
        while definerCandidates:
            definerUpdate = set([])

            for D in definerCandidates:
                D_conjunct_tail, list_edges = self.get_conjunct_tail_for_one_D(D)
                log("definer propogation:", D, D_conjunct_tail, list_edges)
                if D_conjunct_tail:
                    self.D_prop_one_D(D, D_conjunct_tail, list_edges)
                    processed_candidate.add(D)
                elif D_conjunct_tail == False:
                    definers2OtherDefinersInHead[D] = list_edges
                else:
                    invalid_candidate.add(D)

            log("processed_candidate", processed_candidate)
            definerUpdate.update([D for D in definers2OtherDefinersInHead if
                                  definers2OtherDefinersInHead[D]&processed_candidate
                                  and D not in processed_candidate and D not in invalid_candidate])
            definerCandidates = definerUpdate
            log("definerCandidate", definerCandidates)

        return
