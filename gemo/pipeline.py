import copy

from .resolution_over_hypergraph import resolution
from queue import Queue
from .resolution import subH
from func_timeout import FunctionTimedOut
from .horn_encoding import horn_encoding
from .tools import log
from .hypergraph_ont import OWL_THING, OWL_NOTHING
import os
import time


class traversalH(resolution):
    def __init__(self, file):
        super().__init__(file)
        self.ontpath = file
        self.original_edges = frozenset(self.get_hyperedge_id_set())

        self.signature_r = None
        self.signature_c = None

        self.new_e_id_sig = set([])
        self.updated_flag = False

        self.too_many_edges = False
        self.r2non_sig_r = {}

        self.horn_encoding = horn_encoding()

    def compute_Sr(self, edgesInStarModule, rolesInStarModule):
        # add original axioms as answer literals
        if not edgesInStarModule:
            return True
        assert frozenset(self.get_hyperedge_id_set()) == self.original_edges
        for e_id in edgesInStarModule:
            self.horn_encoding.add_iniitial(e_id)

        assert self.horn_encoding.answer_literals

        # preprocessing: compute all set D whose conjunction are empty
        log("Computing S^r...")
        for r in rolesInStarModule:
            try:
                self.extract_Dr(r, self.horn_encoding, edgesInStarModule)
            except FunctionTimedOut:
                # todo: timeout
                return False

                # renew the horn encoding set
            self.horn_encoding.answer_literals = copy.deepcopy(self.sub_H.horn_coding.answer_literals)
            self.horn_encoding.clauses = copy.deepcopy(self.sub_H.horn_coding.clauses)

        for e_id in edgesInStarModule:
            assert e_id in self.horn_encoding.answer_literals

        self.delete_redundant_conjunct()
        log('resulted numer of conjunction:', len(self.result_conjunctD))
        return True

    def clear(self):
        self.too_many_edges = False
        self.r2non_sig_r = {}

        for e_id in self.new_e_id_sig:
            self.remove_hyperedge(e_id)
        self.new_e_id_sig = set([])

        self.horn_encoding = horn_encoding()
        self.result_conjunctD = set([])

        # self.horn_encoding = horn_encoding()

    def e_has_non_sig_r(self, e, type='H'):
        if type == 'H':
            for n in self.get_hyperedge_head(e):
                if isinstance(n, frozenset):
                    if self.get_role(n) not in self.signature_r:
                        return True
        else:
            for n in self.sub_H.get_hyperedge_head(e):
                if isinstance(n, frozenset):
                    if self.sub_H.get_role(n) not in self.signature_r:
                        log(self.sub_H.get_role(n))
                        return True

        return False

    def traversal_module(self, available_edges_star):
        l_original = len(available_edges_star)

        while True:
            available_edges_star = self.traverse_forward(self.signature_c, available_edges_star,
                                                         sig_r=set(self.signature_r))
            if not available_edges_star:
                return available_edges_star
            available_edges_star = self.traverse_backward(self.signature_c, available_edges_star)
            l_new = len(available_edges_star)
            assert l_new <= l_original
            if l_new == l_original or l_new == 0:
                break
            l_original = l_new

        return available_edges_star

    def traverse_forward_LETHE(self, source_nodes, avaliable_edges=None, flag_top=True):
        # Pe consist of tracked hyperedges id
        Pe = set([])
        # Explicitly tracks the set of visited nodes
        visited_nodes_no_D = set([])

        Q = Queue()
        for n in source_nodes:
            assert self.has_node(n)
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
                        Pe.add(hyperedge_id)

                        # Traversing a hyperedge in current_node's forward star yields
                        # the set of head nodes of the hyperedge; visit each head node
                        for n in head_nodes:
                            A_n = self.get_concept(n)
                            r_n = self.get_role(n)
                            if A_n not in visited_nodes_no_D:
                                assert A_n == n or A_n[0] == 'D'
                                if self.has_node(A_n):
                                    # only add A_n if it is not the definer deduced by r not in signature
                                    if not r_n or r_n in self.signature_r:
                                        Q.put(A_n)
                                    else:
                                        assert not isinstance(A_n, int)
                                        assert r_n
                                        assert r_n not in self.signature_r
                                        if r_n in self.r2non_sig_r:
                                            if A_n in self.r2non_sig_r[r_n]:
                                                self.r2non_sig_r[r_n][A_n].add(n)
                                            else:
                                                self.r2non_sig_r[r_n][A_n] = {n}
                                        else:
                                            self.r2non_sig_r[r_n] = {A_n: {n}}
        return Pe

    def traversal_LETHE(self, available_edges):
        if not available_edges:
            return set([])

        self.r2non_sig_r = {}
        Pe = self.traverse_forward_LETHE(self.signature_c, available_edges)
        assert Pe
        set_conjunctD = set([])
        for conjunctD in self.result_conjunctD:
            for r in self.r2non_sig_r:
                if conjunctD.issubset(set(self.r2non_sig_r[r].keys())):
                    set_conjunctD.add(conjunctD)

        log("conjunct of negative D:", set_conjunctD)

        return set_conjunctD

    def Rol_D_all_not_in_Sig(self, D):
        # return True if Rol(D) all not in Signature or non-forgettable r
        # (i,e, Rol(D) in the complement of union of Signature and non-forgettable r),
        #
        # False Otherwise
        assert D[0] == 'D'
        for QrD in self.D2QrD[D]:
            r = self.get_role(QrD)
            if r in self.signature_r or r in self.non_forgetable_r:
                return False
        return True

    def Rol_D_parents_all_not_in_Sig(self, D):
        # return True if (i) D is a definer;
        #             and (ii) there exists D1 such that D \prec D1, Rol(D1) all not in Signature.
        # False Otherwise
        if isinstance(D, str) and D[0] == 'D':
            if self.Rol_D_all_not_in_Sig(D):
                return True
            else:
                for D_pre in self.D_order.get(D, []):
                    if self.Rol_D_all_not_in_Sig(D_pre):
                        return True
        return False

    def renew_subH(self, Pe):
        self.sub_H = subH(self.horn_encoding)

        # initialize signature
        self.sub_H.sig_r = self.signature_r
        self.sub_H.sig_c = self.signature_c
        self.sub_H.id2concept = self.id2concept
        self.sub_H.id2role = self.id2role
        self.sub_H.D2CD = copy.deepcopy(self.D2CD)

        # copy hyperedges
        for e in Pe:
            e_tail, e_head = self.get_hyperedge_tail(e), self.get_hyperedge_head(e)
            # ignore all edges that contain literals of the form "\neg D" such that
            #           there exists D1 such that D \prec D1, Rol(D1) all not in Signature
            if not {n for n in e_tail if self.Rol_D_parents_all_not_in_Sig(n)}:
                self.sub_H.add_hyperedge(e_tail, e_head)
                self.sub_H.r_appeared.update({self.get_role(n) for n in e_head if self.get_role(n)})

                # record the inference
                new_id = self.sub_H.get_hyperedge_id(e_tail, e_head)
                log(e_tail, e_head)
                self.sub_H.horn_coding.add_inferences([e], f"sub:{new_id}")
        return

    def step_A_Res(self):
        log(self.signature_c)
        currentEdges = frozenset(self.sub_H.get_hyperedge_id_set())
        try:
            self.sub_H.forget_new(currentEdges, self.signature_c)
        except FunctionTimedOut:
            log('time out in A-Res')
            return False
            # return -1, 0, l_star, l_conjunct, l_traversal_1, 0, average_size_axiom_star
        return True

    def step_r_Res(self, set_conjunctD):
        # r_Res with conjunct in D again
        new_edges_id = set([])
        for conjunctD in set_conjunctD:
            if not self.sub_H.has_hyperedge(conjunctD, {-1}):
                self.sub_H.add_hyperedge(conjunctD, {-1})
                new_id = self.sub_H.get_hyperedge_id(conjunctD, {-1})

                # horn-encoding
                log(conjunctD, set_conjunctD, self.result_conjunctD)
                self.sub_H.horn_coding.add_inferences([frozenset(conjunctD)], f"sub:{new_id}")
                # if len(conjunctD) == 1:
                new_edges_id.add(new_id)
        log("subH r_appear:", len(self.sub_H.r_appeared))
        log("subH edges:", len(self.sub_H.get_hyperedge_id_set()))

        ## update self.sub_H.D2Qr
        for D in self.D2QrD:
            if self.sub_H.has_node(D):
                self.sub_H.D2QrD[D] = {D2Qr for D2Qr in self.D2QrD[D] if self.sub_H.has_node(D2Qr)}
        try:
            self.sub_H.r_Res(new_edges_id)
        except FunctionTimedOut:
            log('time out in r_Res')
            return False

        log("new edges:", new_edges_id)

        # delete edges in D^r_\perp or edges contain role not in signature
        edges_to_delete = {e for e in self.sub_H.get_hyperedge_id_set() if
                           self.e_has_non_sig_r(e, 'subH') == True or e in new_edges_id}
        for e_id in edges_to_delete:
            self.sub_H.remove_hyperedge(e_id)

        return self.sub_H.get_hyperedge_id_set()

    def mapback2sub_ont(self):
        con = 'Final'
        pre_edges = [f"sub:{e}" for e in self.sub_H.get_hyperedge_id_set()]

        self.sub_H.horn_coding.add_inferences(pre_edges, con)

        self.sub_H.horn_coding.clean()
        # l_greedy = len(self.sub_H.horn_coding.search(con))
        Pe_deductM = self.sub_H.horn_coding.search_all(con)

        return Pe_deductM

    def computeUIbyLETHE(self, path_ont, sig_path, path_record):
        self.sub_H.hypergraph2ont(path_ont, 'originalForm')
        # todo add timeout 650
        command_UI = f'timeout 600 java -jar test_LETHE.jar {path_ont} {sig_path} {path_record}'
        os.system(command_UI)
        return

    def D_ELim(self):
        avaliable_r = self.non_forgetable_r | self.signature_r
        edgesCandidate = set([])
        # collect all edges has form $\neg D_1\sqcup \cdots\sqcup \neg D_n$.
        for e in self.sub_H.get_backward_star(-1):
            if not {n for n in self.sub_H.get_hyperedge_tail(e) if isinstance(n, int)}:
                edgesCandidate.add(e)

        # all_edges: record all conjunct D applied for rule conjD-ELim
        all_edges = copy.deepcopy(edgesCandidate)
        while True:
            newEdges = set([])
            for e in edgesCandidate:
                newEdges.update(self.sub_H.D_Elim_for_e(e, avaliable_r))

            edgesCandidate = set([])
            for e in newEdges & self.sub_H.get_backward_star(-1):
                # collect new generated edges of the form $\neg D_1\sqcup \cdots\sqcup \neg D_n$.
                if not {n for n in self.sub_H.get_hyperedge_tail(e) if isinstance(n, int)}:
                    edgesCandidate.add(e)
                    all_edges.add(e)

            if not edgesCandidate:
                break

        # delete all edges has form $\neg D_1\sqcup \cdots\sqcup \neg D_n$.
        for e in all_edges:
            self.sub_H.remove_hyperedge(e)

        size_result, len_result, maxLenAxiomInResult = self.sub_H.getLength()
        return size_result, len_result, maxLenAxiomInResult

    def D_prop(self, type_delete=False):
        subHDefiners = set([])
        for n in self.sub_H.get_node_set():
            if isinstance(n, str):
                assert n[0] == 'D'
                if not type_delete:
                    subHDefiners.add(n)
            elif isinstance(n, frozenset):
                D, _ = self.get_role_and_definer(n)
                assert D[0] == 'D'
                # if not type_delete or self.sub_H.has_node(D):
                subHDefiners.add(D)

        log("D_prop", len(subHDefiners), len(self.sub_H.sig_r))
        self.sub_H.D_prop(subHDefiners)
        log(len(self.sub_H.get_backward_star(-1)))

        size_result, len_result, max_len_result = self.sub_H.getLength()
        return size_result, len_result, max_len_result

    def test_LETHE(self, pathSig4UI):
        # clear computation results of other signatures
        self.clear()

        # star module
        available_edges_star = self.star_module(self.signature_r, self.signature_c)
        l_star = len(available_edges_star)
        log("star:", l_star)

        rolesInStarModule = set([])
        for e_id in available_edges_star:
            rInTail = {self.get_role(n) for n in self.get_hyperedge_tail(e_id) if isinstance(n, frozenset)}
            rolesInStarModule.update(rInTail)

        flag_Sr = self.compute_Sr(available_edges_star, rolesInStarModule)
        if flag_Sr == False:
            return True

        # for each signature, we compute general module over a new sub_H by copying related clauses
        self.renew_subH(available_edges_star)

        # doing r_Res step
        edges_after_r_res = self.step_r_Res(self.result_conjunctD)
        if edges_after_r_res == False:
            return True

        path_gm = "rolE.owl"
        path_record_gm = "summary_UIfromRolE_new.csv"
        self.computeUIbyLETHE(path_gm, pathSig4UI, path_record_gm)

        return

    def recordResult(self):
        path_gm = os.path.join("gmStar.owl")
        self.sub_H.hypergraph2ont(path_gm, 'gmStar')
        return

    def main(self, path_gm_star=None, path_gm=None, path_dm_clauses=None):
        """Compute gm*_Sigma(O) (and optionally gm_Sigma(O) and the traced clauses of the
        deductive module) for the loaded clauses and signature.

        Returns a dict with statistics. Raises GeMoTimeout if a step times out."""
        # clear computation results of other signatures
        self.clear()

        start_time = time.time()
        # star module
        available_edges_star = self.star_module(self.signature_r, self.signature_c)
        l_star = len(available_edges_star)
        log("star:", l_star)

        rolesInStarModule = set([])
        for e_id in available_edges_star:
            rInTail = {self.get_role(n) for n in self.get_hyperedge_tail(e_id) if isinstance(n, frozenset)}
            rolesInStarModule.update(rInTail)

        flag_Sr = self.compute_Sr(available_edges_star, rolesInStarModule)
        if flag_Sr == False:
            raise GeMoTimeout("time out in computing D_Sigma(O) (role isolation)")

        # for each signature, we compute general module over a new sub_H by copying related clauses
        self.renew_subH(available_edges_star)

        # doing r_Res step
        edges_after_r_res = self.step_r_Res(self.result_conjunctD)
        if edges_after_r_res is False:
            raise GeMoTimeout("time out in computing the role elimination step")
        l_after_r_res = len(edges_after_r_res)

        # doing A-Res step
        flag_success = self.step_A_Res()
        log('len edges after r_Res', l_after_r_res)
        if not flag_success:
            raise GeMoTimeout("time out in computing the concept elimination step")

        size_gm, len_gm, max_gm = self.sub_H.getLength()
        if path_gm:
            # gm_Sigma(O) of Theorem 4: definers replaced by C_D, no optimisation
            self.sub_H.hypergraph2ont(path_gm, 'gmStar')

        # optimization step
        self.D_ELim()
        size_gm_new, len_gm_new, max_gm_new = self.D_prop()

        len_DefinersLeft = len({n for n in self.sub_H.get_node_set() if isinstance(n, str) and n[0] == 'D'})

        # save gm^* module
        if path_gm_star:
            self.sub_H.hypergraph2ont(path_gm_star, 'gmStar')

        # compute deductive module
        Pe_deductM = self.mapback2sub_ont()
        size_deductM, len_deductM, max_deductM = self.getDeductLength(Pe_deductM)
        log('length fo gm', len_gm)
        log('len edges gm^*', len_gm_new)
        log('number of definers left in gm^*:', len_DefinersLeft)
        log("length of Deductive module:", len_deductM)

        log(f"finished in {time.time() - start_time}s!")
        return {
            "star_module_clauses": l_star,
            "gm": {"clauses": size_gm, "length": len_gm, "max_axiom_length": max_gm},
            "gm_star": {"clauses": size_gm_new, "length": len_gm_new, "max_axiom_length": max_gm_new,
                        "definers_left": len_DefinersLeft},
            "deductive_module_clauses": sorted(Pe_deductM),
        }

    def load_signature(self, path_sig):
        """Read a signature file.

        Format of the original prototype: first line = concept names, second line = role
        names, separated by whitespace. Names may be written with or without <...>.
        Names on further lines are classified with the ontology's signature. Names that
        do not occur in the (normalised) ontology cannot influence the result and are
        ignored; they are returned for reporting."""
        with open(path_sig, 'r', encoding='utf-8') as f:
            lines = f.read().splitlines()

        concepts, roles, unknown = set(), set(), []
        for i, line in enumerate(lines):
            for name in line.split():
                if name.startswith('<') and name.endswith('>'):
                    name = name[1:-1]
                is_c, is_r = name in self.concepts2id, name in self.roles2id
                if is_c and (i != 1 or not is_r):
                    concepts.add(self.concepts2id[name])
                elif is_r:
                    roles.add(self.roles2id[name])
                elif name not in (OWL_THING, OWL_NOTHING, "owl:Thing", "owl:Nothing"):
                    unknown.append(name)

        self.signature_c = frozenset(concepts)
        self.signature_r = frozenset(roles)
        return unknown


class GeMoTimeout(Exception):
    pass
