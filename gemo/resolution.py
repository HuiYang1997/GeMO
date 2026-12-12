# from halp.directed_hypergraph import DirectedHypergraph
import copy
import heapq
import time

from .hypergraph_ont import Hypergraph_ont
from itertools import product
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
        self.derived_clauses = set([])
        # role-isolation sub-hypergraphs pre[r] only: definer -> set of (Q, role) of its role
        # literals Q role.D in cl(O) (see unusable_definers); None = no pruning
        self.definer_literals = None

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

    @staticmethod
    def canon_clause(tail, head):
        """Normal form of a derived clause tail -> head (tail = negative, head = positive
        literals). 0 (top) is neutral in a tail and -1 (bottom) in a head; an empty tail is
        written {0} and an empty head {-1}. Returns None for a tautology."""
        tail = set(tail) - {0}
        head = set(head) - {-1}
        if tail & head or 0 in head or -1 in tail:
            return None
        return (tail or {0}), (head or {-1})

    def may_subsume(self, e):
        """Eligibility of the clause e as a subsumer, the one policy for forward subsumption
        (find_subsumer) and backward subsumption (deleteRedundantEdges). Every clause is
        eligible, except top <= bot in a role-isolation sub-hypergraph pre[r]: D_Sigma(O) is read
        from the clauses not D_1 u ... u not D_n of pre[r], and top <= bot is not exported, so it
        must neither block nor delete any clause there (in particular not the empty-tail
        premises T <= Q s.D of further r-Rule steps). In the main sub-hypergraph top <= bot
        subsumes every clause (Theorems 4 and 5)."""
        if self.type == 'sub':
            return True
        return bool(set(self.get_hyperedge_tail(e)) - {0} or set(self.get_hyperedge_head(e)) - {-1})

    def find_subsumer(self, tail, head):
        """Id of an edge whose clause subsumes tail -> head (subset of literals, modulo the
        neutral 0 in tails and -1 in heads), or None. Only eligible clauses (may_subsume) are
        used."""
        tail = set(tail) - {0}
        head = set(head) - {-1}
        cands = set()
        for n in tail:
            if self.has_node(n):
                cands.update(self.get_forward_star(n))
        for n in head:
            if self.has_node(n):
                cands.update(self.get_backward_star(n))
        if self.has_node(0):
            cands.update(self.get_forward_star(0))  # clauses with an empty tail
        for e in cands:
            t = set(self.get_hyperedge_tail(e)) - {0}
            h = set(self.get_hyperedge_head(e)) - {-1}
            if t <= tail and h <= head and self.may_subsume(e):
                return e
        return None

    def unusable_definers(self, tail):
        """Role isolation (pre[r] graphs, definer_literals set) only: True if the definers of
        the tail are not usable, i.e. no role s has a literal Q s.D for every definer D of the
        tail and A s.D for all of them but at most one. Such a clause is not derived.

        This loses no conflict that get_result accepts (Def. 4 (i)) and changes nothing else:
        * in pre[r] a negative definer leaves a clause only as part of the r-Rule premise
          not D_1 u ... u not D_n (e_neg), whose definers are consumed together: the A-Rule
          resolves on concept names only, and the r-Rule copies the whole tails of its other
          premises into the conclusion. So the definers of a clause stay in all its
          descendants until one of them is used as e_neg as a whole;
        * e_neg for a role s needs Q s.D for all its definers and A s.D for all but at most one
          (role_rule_premise_patterns (a), (b)); get_result accepts a clause for r only if all
          its definers have a (qualifying) literal under r and at most one has no A r.D. Both
          need a usable tail (the literals of cl(O) used here include those of the pre[r]
          graph and the qualifying ones);
        * supersets of an unusable set are unusable. Hence every descendant of a clause with an
          unusable tail has one, is never e_neg and never accepted; and such a clause never
          subsumes a clause with a usable tail. The clauses with usable tails, their
          inferences and their subsumptions are therefore exactly those of the unpruned
          saturation.
        Nested roles keep what they need: e.g. E s.D_1 with A s.D_2 is usable for s; dropped are
        only combinations no rule can consume, e.g. two existential-only definers of one role,
        or definers of different roles. (After split_shared_definers every definer has exactly
        one literal; the test is written for several to stay safe.)"""
        if self.definer_literals is None:
            return False
        definers = [n for n in tail if self.is_definer(n)]
        if len(definers) <= 1:
            return False
        roles = None
        for D in definers:
            rs = {r for _, r in self.definer_literals.get(D, ())}
            roles = rs if roles is None else roles & rs
            if not roles:
                return True
        for r in roles:
            if sum(1 for D in definers if ('A', r) not in self.definer_literals[D]) <= 1:
                return False
        return True

    def add_derived_clause(self, tail, head, pre_edges):
        """Add the conclusion tail -> head of an inference with premises pre_edges (Horn atoms)
        and record the inference. Returns the new edge id, or None if the conclusion is a
        tautology, already present, subsumed by a clause of the hypergraph (forward
        subsumption: the subsuming clause stays and is used instead, which keeps the
        saturation complete), or (role isolation) has definers that can never be used
        (unusable_definers)."""
        clause = self.canon_clause(tail, head)
        if clause is None:
            return None
        tail, head = clause
        key = (frozenset(tail), frozenset(head))
        if key in self.derived_clauses or self.has_hyperedge(tail, head):
            # a derived clause is added once: if it was deleted later (subsumed, or containing
            # an eliminated symbol), deriving it again adds nothing; this also makes the
            # saturation loops terminate
            return None
        self.derived_clauses.add(key)
        if self.unusable_definers(tail) or self.find_subsumer(tail, head) is not None:
            return None
        self.add_hyperedge(tail, head)
        new_id = self.get_hyperedge_id(tail, head)
        self.horn_coding.add_inferences(pre_edges, f"{self.type}:{new_id}")
        return new_id

    def combine_two_edge_by_A(self, e_b, e_f, A):
        # A-rule on the concept name A: e_b has A in its head (C1 u A), e_f has A in its tail
        # (C2 u not A); the conclusion is C1 u C2
        new_tail = (set(self.get_hyperedge_tail(e_b)) | set(self.get_hyperedge_tail(e_f))) - {A}
        new_head = (set(self.get_hyperedge_head(e_b)) | set(self.get_hyperedge_head(e_f))) - {A}
        nodes_to_renew = (new_tail | new_head) - {0, -1}

        new_edges = set([])
        new_id = self.add_derived_clause(new_tail, new_head, [f"{self.type}:{e_b}", f"{self.type}:{e_f}"])
        if new_id is not None:
            new_edges.add(new_id)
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

    def deleteRedundantEdges(self, time_budget=10.0):
        """Delete the clauses subsumed by another (eligible, see may_subsume) clause. This is only
        an optimisation, so it stops (keeping the remaining clauses) once the time budget is
        used up. Three passes:
          1. the clauses with an empty tail (T <= C) are minimised among themselves, once;
          2. every clause with a non-empty tail is compared with the remaining empty-tail
             clauses (T <= H subsumes C <= H' iff H is a subset of H'), found through an index
             on one head literal of each empty-tail clause; an eligible T <= bot subsumes all;
          3. clauses with a non-empty tail are compared within the groups of clauses sharing a
             tail literal n (a subsumer with a non-empty tail shares all its tail literals with
             the subsumed clause); nodes without forward edges are skipped."""
        deadline = time.monotonic() + time_budget

        def literals(e):
            return (frozenset(self.get_hyperedge_tail(e)) - {0},
                    frozenset(self.get_hyperedge_head(e)) - {-1})

        empty_tail = list(self.get_forward_star(0)) if self.has_node(0) else []
        if len(empty_tail) > 1:
            self.filter_redundancy_new(empty_tail, deadline)
        empty_tail = [e for e in empty_tail if self.has_hyperedge_id(e) and self.may_subsume(e)]

        if empty_tail:
            bottom = [e for e in empty_tail if not literals(e)[1]]
            index = {}
            for e in empty_tail:
                if not bottom:
                    index.setdefault(min(literals(e)[1], key=str), []).append(e)
            for c in list(self.get_hyperedge_id_set()):
                if time.monotonic() > deadline:
                    log('subsumption deletion stopped (time budget used)')
                    return
                tail_c, head_c = literals(c)
                if not tail_c:
                    continue  # empty-tail clauses were handled in pass 1
                if bottom:
                    subsumers = bottom
                else:
                    subsumers = [e for h in head_c for e in index.get(h, ())]
                for e in subsumers:
                    if self.smaller(e, c):
                        self.remove_hyperedge(c)
                        break

        list_signature = [n for n in self.get_node_set() if n != 0]
        list_signature.sort(key=lambda x: len(self.get_forward_star(x)))
        for n in list_signature:
            if time.monotonic() > deadline:
                log('subsumption deletion stopped (time budget used)')
                break
            if self.has_node(n):
                edgesBContain_n = self.get_forward_star(n)
                if len(edgesBContain_n) > 1:
                    self.filter_redundancy_new(set(edgesBContain_n), deadline)
        return

    # resolvent pairs examined exactly when the elimination cost of a name is computed; above
    # this, the product of the occurrence counts is used as an estimate
    ELIMINATION_COST_LIMIT = 4096

    def elimination_cost(self, A):
        """Number of non-tautological resolvents on the concept name A (A-rule with every pair
        of a clause with A and a clause with not A): the clauses that eliminating A adds before
        subsumption. Estimated by the product of the occurrence counts if that is large."""
        e_pos = self.get_backward_star(A)
        e_neg = self.get_forward_star(A)
        if len(e_pos) * len(e_neg) > self.ELIMINATION_COST_LIMIT:
            return len(e_pos) * len(e_neg)
        neg = [(set(self.get_hyperedge_tail(e)), set(self.get_hyperedge_head(e)) - {A}) for e in e_neg]
        cost = 0
        for e in e_pos:
            tail_p = set(self.get_hyperedge_tail(e))
            head_p = set(self.get_hyperedge_head(e)) - {A}
            for tail_n, head_n in neg:
                # the premises are not tautologies (and tails never contain bottom, heads never
                # top), so the resolvent is one iff a name of one premise's tail occurs in the
                # other premise's head
                if tail_p.isdisjoint(head_n) and tail_n.isdisjoint(head_p):
                    cost += 1
        return cost

    def eliminate_names(self, names):
        """Eliminate the concept names (A-rule, Davis-Putnam style: all resolvents on A are added,
        then the clauses with A are removed). The order does not change the result up to
        equivalence, but it can change the number of intermediate clauses exponentially, so it
        is chosen dynamically: next is the name with the fewest non-tautological resolvents
        (elimination_cost) in the current clauses; the costs of the names sharing a clause with
        the eliminated one are recomputed after each step. Ties: fewer occurrences, then the
        smaller id (deterministic)."""
        names = {n for n in names if self.has_node(n)}
        cost = {}
        heap = []

        def push(n):
            c = (self.elimination_cost(n),
                 len(self.get_backward_star(n)) + len(self.get_forward_star(n)), n)
            cost[n] = c
            heapq.heappush(heap, c)

        for n in names:
            push(n)
        while heap:
            c = heapq.heappop(heap)
            n = c[2]
            if n not in names or cost.get(n) != c:
                continue  # eliminated, or a stale entry
            names.discard(n)
            touched = set()
            for e in set(self.get_forward_star(n)) | set(self.get_backward_star(n)):
                touched.update(self.get_hyperedge_tail(e))
                touched.update(self.get_hyperedge_head(e))
            self.forget_one(n, None, None)
            self.remove_node(n)
            for m in touched & names:
                if self.has_node(m):
                    push(m)
                else:
                    names.discard(m)
        return

    def forget_new(self, orginalEdges, signature_c):
        # forget (by the A-rule) all concept names except those in signature_c; definers,
        # top and bottom are kept. signature_c may be empty.
        nodes_list = [n for n in self.get_node_set() if isinstance(n, int)
                      and n != -1 and n != 0 and (n not in signature_c)]
        log("nodes to forget", nodes_list)
        self.eliminate_names(nodes_list)
        self.deleteRedundantEdges()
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
        out_file = open(file_name, 'w', encoding='utf-8')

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

    def filter_redundancy_new(self, setEdges, deadline=None):
        # delete hyperedges subsumed by another one (top in tails and bottom in heads are neutral);
        # stops at the deadline (time.monotonic()) and applies the deletions found so far
        set_e = list(setEdges)
        set_e.sort(key=lambda x: (len(set(self.get_hyperedge_tail(x)) - {0}),
                                  len(set(self.get_hyperedge_head(x)) - {-1})))
        delete_ind = set([])
        for i in range(1, len(set_e)):
            if deadline is not None and time.monotonic() > deadline:
                log('subsumption deletion stopped (time budget used)')
                break
            e_i = set_e[i]
            for j in range(i):
                if j not in delete_ind:
                    e_j = set_e[j]
                    if self.may_subsume(e_j) and self.smaller(e_j, e_i):
                        delete_ind.add(i)
                        break

        for ind in delete_ind:
            self.remove_hyperedge(set_e[ind])

        return False

    def smaller(self, e1, e2):
        # does the clause of e1 subsume the clause of e2 (tail1 <= tail2 and head1 <= head2,
        # modulo top in tails and bottom in heads)?
        tail1 = set(self.get_hyperedge_tail(e1)) - {0}
        tail2 = set(self.get_hyperedge_tail(e2)) - {0}
        if tail1.issubset(tail2):
            head1 = set(self.get_hyperedge_head(e1)) - {-1}
            head2 = set(self.get_hyperedge_head(e2)) - {-1}
            if head1.issubset(head2):
                # record the derivation of e2 from e_1 as inference
                self.horn_coding.add_inferences([f"{self.type}:{e1}"], f"{self.type}:{e2}")
                return True

        return False

    @staticmethod
    def is_definer(n):
        return isinstance(n, str) and n[:1] == 'D'

    def is_definer_clause(self, e):
        # is e of the form  not D1 u ... u not Dn  (D1 n ... n Dn <= bottom)?
        return (self.get_hyperedge_head(e) == {-1}
                and all(self.is_definer(n) for n in self.get_hyperedge_tail(e)))

    def apply_role_rule(self, list_nodes, e_neg, extra_head=()):
        """One application scheme of the r-Rule / conD-Elim (paper, Fig. 2 and 3).
        list_nodes[k] is the role literal Q r.D_k resolved in the k-th premise, e_neg the clause
        not D_1 u ... u not D_n. For every choice of premises C_k u list_nodes[k] the conclusion
        C_1 u ... u C_n u extra_head is added. The conclusions are built premise by premise;
        partial conclusions that are equal are merged and the hopeless ones dropped (see
        hopeless below). Returns the ids of the new edges."""
        # residual literals (tail, head) of the alternatives for every premise position
        alternatives = []
        for node in list_nodes:
            alts = [(e_k, frozenset(self.get_hyperedge_tail(e_k)) - {0},
                     frozenset(self.get_hyperedge_head(e_k)) - {node, -1})
                    for e_k in self.get_backward_star(node)]
            if not alts:
                return set([])
            alternatives.append(alts)
        # mandatory[k]: the literals that every choice of premises for the positions k, k+1, ...
        # adds (per position, the literals common to all its alternatives)
        n = len(list_nodes)
        mandatory = [(frozenset(), frozenset())] * (n + 1)
        for k in reversed(range(n)):
            alts = alternatives[k]
            mandatory[k] = (mandatory[k + 1][0] | frozenset.intersection(*(a[1] for a in alts)),
                            mandatory[k + 1][1] | frozenset.intersection(*(a[2] for a in alts)))

        def hopeless(tail, head, k):
            """Look-ahead for a partial conclusion tail -> head built from the positions < k.
            Every conclusion completing it contains tail | mandatory[k][0] -> head |
            mandatory[k][1] (premises only add literals, and every alternative of a position
            contains that position's mandatory literals; skipping a premise already used only
            restricts the choices). So the partial conclusion can be dropped without losing a
            non-redundant conclusion if this lower bound is
              - a tautology: then so is every completion (adding literals keeps it one);
              - subsumed by an (eligible) clause of the hypergraph: then so is every completion,
                and add_derived_clause would reject each of them (forward subsumption; the
                subsuming clause stays and is used instead, which keeps the saturation
                complete);
              - a clause whose definers can never be used (unusable_definers): then so is
                every completion (that property is preserved by adding literals).
            With mandatory[n] empty this is the plain test of the partial conclusion itself."""
            t, h = tail | mandatory[k][0], head | mandatory[k][1]
            return bool(t & h) or self.unusable_definers(t) or self.find_subsumer(t, h) is not None

        if hopeless(frozenset(), frozenset(extra_head), 0):
            return set([])
        # partial conclusion (tail, head) -> premise edges used for it
        partial = {(frozenset(), frozenset(extra_head)): ()}
        for k in range(n):
            nxt = {}
            for e_k, tail_k, head_k in alternatives[k]:
                for (tail, head), premises in partial.items():
                    if e_k in premises:
                        # one clause used twice: the conclusion contains that premise
                        continue
                    new_tail, new_head = tail | tail_k, head | head_k
                    key = (new_tail, new_head)
                    if key in nxt:
                        continue
                    if hopeless(new_tail, new_head, k + 1):
                        continue
                    # keep the partial conclusions subsumption-minimal: completing a weaker one
                    # adds the same residual literals, so its conclusions are subsumed by those
                    # of the stronger one (or, if the stronger one already used the premise
                    # that would be added, by that premise itself)
                    if any(t <= new_tail and h <= new_head for (t, h) in nxt):
                        continue
                    for key_old in [x for x in nxt if new_tail <= x[0] and new_head <= x[1]]:
                        del nxt[key_old]
                    nxt[key] = premises + (e_k,)
            partial = nxt
            if not partial:
                return set([])

        updated_edges = set([])
        for (tail, head), premises in partial.items():
            pre_edges = [f"{self.type}:{e_neg}"] + [f"{self.type}:{e_k}" for e_k in premises]
            new_id = self.add_derived_clause(tail, head, pre_edges)
            if new_id is not None:
                updated_edges.add(new_id)
        return updated_edges

    def role_rule_premise_patterns(self, e_tail, r):
        """The literal patterns for which the clause not D_1 u ... u not D_n (definers e_tail)
        licenses an r-Rule step for role r:
          (a) E r.D_i together with A r.D_j for all j != i  (K_D = not D_1 u ... u not D_n);
          (b) E r.X (any X) together with A r.D_j for all j  (K_D = not D_2 u ... u not D_n)."""
        patterns = []
        for i in range(len(e_tail)):
            n_i = frozenset(['E', r, e_tail[i]])
            if not self.has_node(n_i):
                continue
            list_nodes = [n_i]
            for j in range(len(e_tail)):
                if j != i:
                    n_j = frozenset(['A', r, e_tail[j]])
                    if not self.has_node(n_j):
                        break
                    list_nodes.append(n_j)
            else:
                patterns.append(list_nodes)

        forall_nodes = []
        for D in e_tail:
            n_j = frozenset(['A', r, D])
            if not self.has_node(n_j):
                break
            forall_nodes.append(n_j)
        else:
            for n in list(self.get_node_set()):
                if (isinstance(n, frozenset) and 'E' in n and self.get_role(n) == r
                        and self.get_role_and_definer(n)[0] not in e_tail):
                    patterns.append([n] + forall_nodes)
        return patterns

    def r_Res_one_turn(self, e):
        # r-Rule for every role r not in the signature, with the clause e = not D_1 u ... u not D_n
        updated_edges = set([])
        if not self.has_hyperedge_id(e) or not self.is_definer_clause(e):
            return updated_edges
        e_tail = sorted(self.get_hyperedge_tail(e))
        for r in self.r_appeared - self.sig_r:
            for list_nodes in self.role_rule_premise_patterns(e_tail, r):
                updated_edges.update(self.apply_role_rule(list_nodes, e))
        return updated_edges

    def D_Elim_for_e(self, e, avaliable_r):
        # conD-Elim (Op1) with the clause e = not D_1 u ... u not D_n, for the roles in avaliable_r:
        #   from C_1 u Q r.D_1, C_j u A r.D_j (j >= 2) derive C_1 u ... u C_n u Q r.bot;
        #   E r.bot = bot is dropped, A r.bot is kept
        updated_edges = set([])
        if not self.has_hyperedge_id(e) or not self.is_definer_clause(e):
            return updated_edges
        e_tail = sorted(self.get_hyperedge_tail(e))
        for r in avaliable_r:
            for i in range(len(e_tail)):
                n_i = frozenset(['E', r, e_tail[i]])
                if self.has_node(n_i):
                    list_nodes = [n_i]
                    for j in range(len(e_tail)):
                        if j != i:
                            n_j = frozenset(['A', r, e_tail[j]])
                            if not self.has_node(n_j):
                                break
                            list_nodes.append(n_j)
                    else:
                        updated_edges.update(self.apply_role_rule(list_nodes, e))

            list_nodes_A = []
            for D in e_tail:
                n_j = frozenset(['A', r, D])
                if not self.has_node(n_j):
                    break
                list_nodes_A.append(n_j)
            else:
                all_bot = f"(all <{self.role_name(r)}> owl:Nothing)"
                updated_edges.update(self.apply_role_rule(list_nodes_A, e, extra_head=(all_bot,)))

        return updated_edges

    def r_Res(self, new_edges):
        """Apply the r-Rule (roles not in the signature) with every clause not D_1 u ... u not Dn
        (new_edges, the clauses of D_Sigma(O) just added, are among them) until nothing new is
        derived: conclusions may contain role literals that are premises of further steps.
        Returns the ids of all derived edges."""
        all_new = set([])
        while True:
            definer_clauses = ({e for e in self.get_backward_star(-1) if self.is_definer_clause(e)}
                               if self.has_node(-1) else set([]))
            derived = set([])
            for e in definer_clauses:
                derived.update(self.r_Res_one_turn(e))
            if not derived:
                break
            all_new.update(derived)
            # drop subsumed clauses before the next round (keeps the premise sets small)
            self.deleteRedundantEdges()
        return all_new

    def resolution(self, new_edges):
        """Saturation used to compute D_Sigma(O) (paper, Lemma 1): all concept names are
        eliminated with the A-rule (Davis-Putnam style: all resolvents on A are added, then the
        clauses with A are removed), and the r-Rule is applied until nothing new is derived.
        Afterwards every clause not D_1 u ... u not D_n entailed by the clauses is subsumed by a
        clause of this form in the hypergraph."""
        self.eliminate_names([n for n in self.get_node_set() if isinstance(n, int) and n > 0])

        self.deleteRedundantEdges()

        if self.has_node(-1):
            self.r_Res({e for e in self.get_backward_star(-1) if self.is_definer_clause(e)})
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

    def split_nodes(self, e_id, head=None, tail=None, as_list=False):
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
        if as_list:
            return setDefiners, setrest
        if not setrest:
            # the clause is  not D_1 u ... u not D_n  (its disjunction of the rest is bottom)
            return setDefiners, 'owl:Nothing'
        elif len(setrest) == 1:
            return setDefiners, setrest[0]
        else:
            return setDefiners, f'(or {" ".join(setrest)})'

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

            e_setD, e_disjuncts = self.split_nodes(e_id, as_list=True)
            # log("conjunct and tail of D", D, head_e, e_setD)
            if len(e_setD) == 1:
                set_counjunct.append(frozenset(e_disjuncts))
                list_edges.append(f"{self.type}:{e_id}")
            else:
                log(self.get_hyperedge_attributes(e_id))
                return None, None

        assert set_counjunct
        # C_2 n ... n C_n, factored as for C_D (LazyCD): a restriction shared by several C_j is
        # written once; the literals are parsed into the shared expression table, so equal
        # subexpressions (e.g. propagated fillers) are represented once
        E = self.D2CD.exprs
        expr = E.factor([[E.parse(lit) for lit in c] for c in set_counjunct])
        return E.text(expr), list_edges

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

                # a set: distinct definers can propagate to the same restriction
                new_head = set()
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
                        new_head.add(new_n)
                    else:
                        new_head.add(n)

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
