import time
import os
from .resolution import subH
from .hypergraph_ont import Hypergraph_ont, _edge_order, _node_key
from .tools import log


class resolution(Hypergraph_ont):
    def __init__(self, file):
        super().__init__()
        # Assume each edge has attributes:
        # {"head": {head, C}, "tail": {n1, n2...},}
        self.load(file)

        log("unfolding:______________")
        for D in self.D2QrD:
            self.unfold_D(D)

        self.edges_tracedbackfrombottom = self.traverse_backward({-1})

        # self.new_e_id_inferences_of_resolution = {}
        self.sub_H = subH()
        self.result_conjunctD = set([])

        self.non_forgetable_r = set([])
        # role literals Q r.D occurring in cl_Sigma(O) (set by the pipeline before D_Sigma(O)
        # is computed; None = every role literal of cl(O))
        self.cl_sigma_role_literals = None

    def _qualifying_literals(self, D):
        QrDs = self.D2QrD.get(D, ())
        if self.cl_sigma_role_literals is None:
            return QrDs
        return {q for q in QrDs if q in self.cl_sigma_role_literals}

    def Definers_follow_r(self, r):
        # extract sub graph between {D_i} (exactly one E r. D_i) to \perp
        # Def. 4 (i): only role literals that occur in cl_Sigma(O) qualify
        definers = {D for D in self.D2QrD if
                    frozenset(['E', r, D]) in self._qualifying_literals(D)
                    or frozenset(['A', r, D]) in self._qualifying_literals(D)}
        return definers

    def extract_Dr(self, r, horn_encod, avaliable_edegs):
        # Horn atoms of this role get their own namespace: edge ids restart at e1 for every role.
        # The graph records its inferences directly in horn_encod (shared, not copied: the
        # atoms of different roles are distinct, and the roles are processed one after another)
        self.sub_H = subH(None, f'pre[{r}]')
        self.sub_H.horn_coding = horn_encod
        assert self.sub_H.horn_coding.answer_literals
        # role literals of every definer in the clauses avaliable_edegs: clauses whose definers
        # can never form a conflict of D_Sigma(O) are not derived (subH.unusable_definers)
        self.sub_H.definer_literals, self.sub_H.definer_parents = self.definer_metadata(avaliable_edegs)
        self.sub_H.iso_role = r

        # find all definers that under role restriction "Q r."
        Definers_r = self.Definers_follow_r(r)
        log("definers follow r", r, Definers_r)
        if not Definers_r:
            return set([])
        # the conflicts get_result can export consist of these definers (useless_definers)
        self.sub_H.exportable_definers = frozenset(Definers_r)

        # locality module for the definers under r, inside the star module for Sigma
        Pe = set(self.star_module(set([]), Definers_r)) & set(avaliable_edegs)
        if not Pe:
            return set([])

        # build subH, in creation order (run-independent: it fixes the ids of the copies)
        for e_id in sorted(Pe, key=_edge_order):
            e_tail, e_head = self.get_hyperedge_tail(e_id), self.get_hyperedge_head(e_id)

            self.sub_H.r_appeared.update({self.get_role(n) for n in e_head if isinstance(n, frozenset)})

            # add edge and record D2
            self.sub_H.add_hyperedge(e_tail, e_head)

            # record the derivation of the copied edge
            sub_e_id = f"{self.sub_H.type}:" + self.sub_H.get_hyperedge_id(e_tail, e_head)
            self.sub_H.horn_coding.add_inferences([e_id], sub_e_id)

            assert e_id in self.sub_H.horn_coding.answer_literals

        # saturate: eliminate all concept names (A-rule), then the r-Rule up to a fixpoint
        self.sub_H.resolution(self.sub_H.get_hyperedge_id_set())

        result_subPe = self.get_result("conjunct", r)
        log("resulted conjunction of definers:", result_subPe)

        return result_subPe

    def definer_metadata(self, edges):
        """(definer -> {(Q, role)} of its literals Q role.D, definer -> the definers of the
        tails of the clauses with such a literal) in the clauses edges (the star module after
        subsumption_minimal), computed once per edge set. Role isolation (unusable_definers,
        useless_definers) needs a superset of the role literals of its graph and, for each
        literal Q s.D of a clause of its graph, the definers that every such clause has in its
        tail: the graph consists of clauses of edges and their conclusions, which create no role
        literal and keep the tails of the premises whose literals they keep, so the literals and
        tails of edges suffice. Taking them from edges instead of cl(O) (audit round 6) drops
        the literals of the clauses deleted as subsumed: e.g. A <= bot subsumes A <= E r.W, and
        the definer of W, with no literal left, is then unusable (it can be read as empty), not
        a definer with a literal E r.D_W whose empty parent set is always usable."""
        key = frozenset(edges)
        cached = getattr(self, '_definer_metadata', None)
        if cached is not None and cached[0] == key:
            return cached[1]
        lits, parents = {}, {}
        # in creation order: the order of the definers in these dicts is the order in which
        # useless_definers tries its bounded tests (run-independent)
        for e in sorted(key, key=_edge_order):
            tail_definers = [n for n in self.get_hyperedge_tail(e) if isinstance(n, str) and n[:1] == 'D']
            for n in sorted(self.get_hyperedge_head(e), key=_node_key):
                if isinstance(n, frozenset):
                    D, r = self.get_role_and_definer(n)
                    lits.setdefault(D, set()).add(('E' if 'E' in n else 'A', r))
                    parents.setdefault(D, set()).update(tail_definers)
        result = (lits, {D: frozenset(ps) for D, ps in parents.items()})
        self._definer_metadata = (key, result)
        return result

    def get_result(self, type='edge_id', r=None):
        """Collect the clauses not D_1 u ... u not D_n of the saturated sub-hypergraph that belong
        to D_Sigma(O) for the role r (paper, Def. 4 (i)): every D_i occurs under r, and at most
        one of them occurs only under an existential restriction E r.D_i."""
        result_sube = set([])
        if self.sub_H.has_hyperedge({0}, {-1}):
            # top <= bot (subH.resolution): the empty conflict, which subsumes all others
            e = self.sub_H.get_hyperedge_id({0}, {-1})
            self.sub_H.horn_coding.add_inferences([f"{self.sub_H.type}:{e}"], frozenset())
            result_sube.add(e if type == 'edge_id' else frozenset())
        elif self.sub_H.has_node(-1):
            # in creation order: the order of the recorded inferences breaks ties between equally
            # cheap proofs (horn_encoding._justify), run-independently
            for sub_e_id in sorted(self.sub_H.get_backward_star(-1), key=_edge_order):
                e_tail = self.sub_H.get_hyperedge_tail(sub_e_id)

                if not all(isinstance(n, str) and n[:1] == 'D' for n in e_tail):
                    # we only consider clauses with only negative definers
                    continue

                n_only_exist, ok = 0, True
                for n in e_tail:
                    QrDs = self._qualifying_literals(n)
                    has_A = frozenset(['A', r, n]) in QrDs
                    has_E = frozenset(['E', r, n]) in QrDs
                    if not (has_A or has_E):
                        ok = False
                        break
                    if not has_A:
                        n_only_exist += 1
                if ok and n_only_exist <= 1:
                    # horn-encoding
                    self.sub_H.horn_coding.add_inferences([f"{self.sub_H.type}:{sub_e_id}"], frozenset(e_tail))
                    if type == 'edge_id':
                        result_sube.add(sub_e_id)
                    else:
                        result_sube.add(frozenset(e_tail))

        if type != 'edge_id':
            self.result_conjunctD.update(result_sube)

        return result_sube

    def delete_redundant_conjunct(self):
        # keep only the minimal definer sets (paper, Def. 4): a superset of another set is
        # redundant. Sets are taken by increasing size (distinct sets of equal size are never
        # subsets of each other); a kept set is indexed under one of its definers, and a set is
        # compared only with the kept sets indexed under one of its own definers
        result_sube = sorted(self.result_conjunctD, key=lambda s: (len(s), sorted(s)))
        if result_sube and not result_sube[0]:
            self.result_conjunctD = {result_sube[0]}
            return
        # (the sets are distinct; those of one size are indexed after the whole size, so equal
        # sizes are never compared)
        kept, index, batch = [], {}, []
        for i, s in enumerate(result_sube):
            if i and len(s) != len(result_sube[i - 1]):
                for b in batch:
                    index.setdefault(min(b), []).append(b)
                batch = []
            if any(k <= s for D in s for k in index.get(D, ())):
                continue
            kept.append(s)
            batch.append(s)
        self.result_conjunctD = set(kept)
        return

