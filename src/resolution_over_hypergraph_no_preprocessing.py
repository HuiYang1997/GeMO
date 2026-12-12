import time
import os
from src.resolution import subH
from src.Hypergraph_ont import Hypergraph_ont
from func_timeout import func_set_timeout


class resolution(Hypergraph_ont):
    def __init__(self, file):
        super().__init__()
        # Assume each edge has attributes:
        # {"head": {head, C}, "tail": {n1, n2...},}
        self.load(file)

        print("unfolding:______________")
        for D in self.D2QrD:
            self.unfold_D(D)

        self.edges_tracedbackfrombottom = self.traverse_backward({-1})

        # self.new_e_id_inferences_of_resolution = {}
        self.sub_H = subH()
        self.result_conjunctD = set([])

        self.non_forgetable_r = set([])

    def Definers_follow_r(self, r):
        # extract sub graph between {D_i} (exactly one E r. D_i) to \perp
        definers = {D for D in self.D2QrD if
                    frozenset(['E', r, D]) in self.D2QrD[D] or frozenset(['A', r, D]) in self.D2QrD[D]}
        return definers

    @func_set_timeout(600)
    def extract_Dr(self, r, horn_encod, avaliable_edegs):
        self.sub_H = subH(horn_encod, 'pre')
        assert self.sub_H.horn_coding.answer_literals

        # find all definers that under role restriction "Q r."
        Definers_r = self.Definers_follow_r(r)
        print("definers follow r", r, Definers_r)

        Pe = self.star_module(avaliable_edegs, Definers_r)
        if not Pe:
            return set([])

        # build subH
        for e_id in Pe:
            e_tail, e_head = self.get_hyperedge_tail(e_id), self.get_hyperedge_head(e_id)

            self.sub_H.r_appeared.update({self.get_role(n) for n in e_head if isinstance(n, frozenset)})

            # add edge and record D2
            self.sub_H.add_hyperedge(e_tail, e_head)

            # record the derivation of
            sub_e_id = "pre:"+self.sub_H.get_hyperedge_id(e_tail, e_head)
            self.sub_H.horn_coding.add_inferences([e_id], sub_e_id)

            # assert tuple_e in self.sub_H.horn_coding.edges2id
            assert e_id in self.sub_H.horn_coding.answer_literals

        # forget all A
        # resolution by rule r-Res
        # initial_edges = self.sub_H.get_backward_star(-1)
        initial_edges = self.sub_H.get_hyperedge_id_set()
        self.sub_H.resolution(initial_edges)

        result_subPe = self.get_result("conjunct")
        print("resulted conjunction of definers:", result_subPe)

        return result_subPe

    def get_result(self, type='edge_id'):
        # final all edges of the form {D_1, ..., D_n}->{-1}
        result_sube = set([])
        if self.sub_H.has_node(-1):
            for sub_e_id in self.sub_H.get_backward_star(-1):
                e_tail = self.sub_H.get_hyperedge_tail(sub_e_id)

                if not {1 for n in e_tail if isinstance(n, int)}:
                    # we only consider clauses with only negative definers

                    # l_1 is the number of definers that do not appear with \forall
                    l_1 = len({n for n in e_tail if
                               not {1 for Q2r in self.D2QrD[n] if 'A' in Q2r}
                               })

                    # l_e is the number of definers that only appear with \forall
                    l_2 = len({n for n in e_tail if
                               not {1 for Q2r in self.D2QrD[n] if 'E' in Q2r}
                               })
                    if l_1 < len(e_tail) and l_2 <= 1:
                        # we require there is at least one D appear with \forall r D
                        # and at most two D appear with \forall only

                        # horn-encoding
                        self.sub_H.horn_coding.add_inferences([f"pre:{sub_e_id}"], frozenset(e_tail))
                        if type == 'edge_id':
                            result_sube.add(sub_e_id)

                        else:
                            assert e_tail
                            result_sube.add(frozenset(e_tail))

        if type != 'edge_id':
            self.result_conjunctD.update(result_sube)

        return result_sube

    def delete_redundant_conjunct(self):
        result_sube = list(self.result_conjunctD)
        result_sube.sort(key=lambda x: len(x))
        delete_ind = set([])
        for i in range(len(result_sube)):
            e_i = result_sube[i]
            for j in range(i):
                if j not in delete_ind:
                    e_j = result_sube[j]
                    if e_i.issubset(e_j):
                        delete_ind.add(j)

        self.result_conjunctD = {result_sube[i] for i in range(len(result_sube)) if i not in delete_ind}
        return


if __name__ == "__main__":
    # file = "data/pizza/pizza.clauses"
    ont_path = "data/Ontologies-Less-Than-10000"
    clauses_path = "data/test_clauses"
    test_files = os.listdir(ont_path)

    f = open("test_summary_ont_r.csv", 'w')
    f.write("ontology, r, num_conjunctD\n ")
    f1 = open("test_summary_ont.csv", 'w')
    f1.write("ontology, time_cost, num_conjunctD, num_conjunctD(filtered)\n ")
    print(len(test_files), len(os.listdir(ont_path)))
    for file in test_files:
        flag_time_out = False

        file_path = os.path.join(ont_path, file)
        out_path = os.path.join(clauses_path, file)
        assert os.path.exists(out_path)
        if not os.path.exists(out_path):
            command = f"java -jar Ont2clauses.jar {file_path} {out_path}"
            os.system(command)
            time.sleep(1)

        start_t = time.time()
        h = resolution(out_path)
        Pe = h.traverse_backward({-1})
        print('____________________________')
        print(file, len(Pe))

        h.D = frozenset(h.D2QrD.keys())
        num_conjunctD = 0
        for r in h.roles:
            result_e = h.extract_Dr(r)
            print(r, len(result_e))
            # for e in result_e:
            #     print(h.get_hyperedge_attributes(e))
            f.write(f"{file},{r},{len(result_e)}\n")
            num_conjunctD += len(result_e)
        h.delete_redundant_conjunct()
        f.flush()
        f1.write(f"{file}, {time.time() - start_t}, {num_conjunctD},{len(h.result_conjunctD)}\n")
        # print("time out r, all r", len(time_out_file2r[file]), len(h.roles))
        print(len(h.new_edge2pre_edges))

    f.close()
    f1.close()
    print('finished!')

    # i = 0
    # for file in time_out_file2r:
    #     if time_out_file2r[file]:
    #         i += 1
    #         out_path = os.path.join(clauses_path, file)
    #         h = resolution(out_path)
    #         print(f"{file}, {len(time_out_file2r[file])}, {len(h.roles)}")
    # print(i, len(time_out_file2r))
