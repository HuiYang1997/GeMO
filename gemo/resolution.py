# from halp.directed_hypergraph import DirectedHypergraph
import copy
import heapq
import time
from collections import deque

from .hypergraph_ont import Hypergraph_ont, _edge_order
from itertools import product
from .horn_encoding import horn_encoding
from .tools import log


def _node_key(n):
    # run-independent sort key of a node (int, str or frozenset role literal)
    if isinstance(n, frozenset):
        return (2, 0, tuple(sorted(map(str, n))))
    if isinstance(n, int):
        return (0, n, ())
    return (1, 0, (str(n),))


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
        # pre[r] graphs only (see useless_definers): the role r of the graph, and definer ->
        # the definers of the tail of the clauses of cl(O) with its literal Q s.D (its parents)
        self.iso_role = None
        self.definer_parents = None
        self._useless_cache = {}
        self._exist_parents_index = None
        # role -> existential role literals E role.D of the graph, while r_Res runs
        self._exists_by_role = None

        self.horn_coding = horn_encoding()
        if horn_ENCODE:
            self.horn_coding.answer_literals = copy.deepcopy(horn_ENCODE.answer_literals)
            self.horn_coding.clauses = copy.deepcopy(horn_ENCODE.clauses)

    # literals of an edge without copying: halp keeps the frozen tail and head of every edge,
    # and edge ids are never reused
    def ftail(self, e):
        return self._hyperedge_attributes[e]["__frozen_tail"]

    def fhead(self, e):
        return self._hyperedge_attributes[e]["__frozen_head"]

    def literals(self, e):
        """(tail, head) of the edge e without the neutral 0 (tail) and -1 (head), frozen."""
        t, h = self.ftail(e), self.fhead(e)
        return (t - {0} if 0 in t else t), (h - {-1} if -1 in h else h)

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
        tail = frozenset(tail) - {0}
        head = frozenset(head) - {-1}
        seen = set()
        stars = [self._forward_star[n] for n in tail if n in self._forward_star]
        stars += [self._backward_star[n] for n in head if n in self._backward_star]
        if 0 in self._forward_star:
            stars.append(self._forward_star[0])  # clauses with an empty tail
        for star in stars:
            for e in star:
                if e in seen:
                    continue
                seen.add(e)
                t, h = self.literals(e)
                if t <= tail and h <= head and self.may_subsume(e):
                    return e
        return None

    def candidate_work(self, tail, head):
        """Number of edges find_subsumer(tail, head) may examine (sum of the star sizes)."""
        w = len(self._forward_star.get(0, ()))
        for n in tail:
            w += len(self._forward_star.get(n, ()))
        for n in head:
            w += len(self._backward_star.get(n, ()))
        return w

    def unusable_definers(self, tail):
        """Role isolation (pre[r] graphs, definer_literals set) only: True if the definers of
        the tail are not usable, i.e. no role s has a literal Q s.D for every definer D of the
        tail and A s.D for all of them but at most one, or if they are useless
        (useless_definers). Such a clause is not derived.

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
            return bool(definers) and self.useless_definers(definers)
        return self._unusable_set(definers) or self.useless_definers(definers)

    def _unusable_set(self, definers):
        # the plain test of unusable_definers for a set of (at least two) definers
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

    def useless_definers(self, definers):
        """pre[r] graphs only: True if the set T of definers (of a clause tail) is useless: T
        can never be exported for the role r of the graph, and every r-Rule step that could
        consume T (or a superset of it) as e_neg has an unusable conclusion.

        Let parents(D) be the definers of the tail of the clauses of cl(O) with the literal
        Q s.D (one context per definer after split_shared_definers). Every clause of pre[r]
        with a literal Q s.D has parents(D) in its tail: true for cl(O), and inherited by every
        conclusion (the A-Rule and the r-Rule keep the tails of the premises whose head
        literals they keep). So an r-Rule step for a role s with e_neg = T uses premises with
        the literals Q s.D (D in T), and in pattern (b) also E s.X (X not in T), and its
        conclusion has  Par(T) = union of parents(D), D in T  (plus parents(X)) in its tail. T
        is useless if (i) some definer of T has no literal under r in cl(O) (then no clause
        with T in its tail is accepted by get_result) and (ii) for every role s and every
        pattern (a), (b) of role_rule_premise_patterns that T could have under s (judged from
        the literals of cl(O), a superset of those of the graph), Par(T) (resp. Par(T) |
        parents(X)) is unusable (_unusable_set), so every such conclusion is pruned by
        unusable_definers. Both conditions hold for every superset of T (a pattern of a
        superset contains a pattern of T: (a) with E s.D_i, D_i in T, is (a) for T; with D_i
        not in T it is (b) for T with X = D_i; (b) stays (b)). Hence, as for unusable tails,
        the descendants of a clause with a useless tail have useless tails, are never accepted,
        and only yield pruned conclusions when used as e_neg; a clause with a useless tail
        subsumes only clauses with useless tails. Not deriving them changes neither the
        accepted conflicts nor the inferences and subsumptions of the other clauses.
        Example: A <= E r.(E s.W), B <= E r.(A s.X1 n A s.Y1 n ...): every s-conflict of the
        A s.X_i definers needs E s.D_W, whose parent P (under E r) and their parent Q (under
        E r) form the unusable pair {P, Q}: the two r-successors may differ."""
        if self.iso_role is None or self.definer_parents is None:
            return False
        key = frozenset(definers)
        res = self._useless_cache.get(key)
        if res is None:
            res = self._compute_useless(key)
            self._useless_cache[key] = res
        return res

    def _compute_useless(self, T):
        lits = self.definer_literals
        r0 = self.iso_role
        if all(any(r == r0 for _, r in lits.get(D, ())) for D in T):
            return False  # could be exported for r0
        par = frozenset().union(*(self.definer_parents.get(D, frozenset()) for D in T))

        def usable(bound):
            return len(bound) <= 1 or not self._unusable_set(bound)

        roles = None
        for D in T:
            rs = {r for _, r in lits.get(D, ())}
            roles = rs if roles is None else roles & rs
        for s in sorted(roles or ()):
            non_universal = [D for D in T if ('A', s) not in lits[D]]
            if len(non_universal) <= 1:
                # pattern (a): E s.D_i for the definer(s) of T allowed to be existential
                cands = non_universal or list(T)
                if any(('E', s) in lits[D] for D in cands) and usable(par):
                    return False
            if not non_universal:
                # pattern (b): any E s.X with X not in T
                for parents, Xs in self._exist_parents(s).items():
                    if any(X not in T for X in Xs) and usable(par | parents):
                        return False
        return True

    def _exist_parents(self, s):
        # parents(X) -> [X] for the definers X with a literal E s.X in cl(O)
        index = self._exist_parents_index
        if index is None:
            index = {}
            for X, X_lits in self.definer_literals.items():
                for q, r in X_lits:
                    if q == 'E':
                        index.setdefault(r, {}).setdefault(
                            self.definer_parents.get(X, frozenset()), []).append(X)
            self._exist_parents_index = index
        return index.get(s, {})

    def rejects(self, tail, head):
        """True if add_derived_clause would not add tail -> head (canonical, see canon_clause):
        already derived, present, with unusable definers, or subsumed."""
        key = (frozenset(tail), frozenset(head))
        return (key in self.derived_clauses or self.has_hyperedge(tail, head)
                or self.unusable_definers(tail) or self.find_subsumer(tail, head) is not None)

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
            _, new_edges_A = self.combine_two_edge_by_A(e_b, e_f, A)
            new_edges.update(new_edges_A)

        return new_edges

    def deleteRedundantEdges(self, time_budget=10.0):
        """Delete the clauses subsumed by another (eligible, see may_subsume) clause. This is only
        an optimisation, so it stops (keeping the remaining clauses) once the time budget is
        used up.

        One pass over the clauses in order of increasing number of literals (0 in tails and -1
        in heads are neutral). A subsumer has at most as many literals as the clause it
        subsumes, and one with as many has the same literals, so it comes first. Every kept
        eligible clause is indexed under one of its literals (its rarest one); a clause is
        compared only with the kept clauses indexed under one of its own literals, which
        include all its kept subsumers (the indexed literal of a subsumer is one of its
        literals, hence one of the subsumed clause). A deleted clause is not indexed: whatever
        it subsumes is subsumed by its own subsumer, which comes earlier and is kept or itself
        deleted by an earlier one, and so on. An eligible clause without literals (top <= bot
        in the main graph) subsumes every later clause. So a clause is deleted iff an eligible
        clause subsumes it (keeping the first of equal ones), and distinct clauses of equal
        size, or clauses without a common literal, are not compared at all."""
        deadline = time.monotonic() + time_budget
        lits = {}
        freq = {}
        for e in self.get_hyperedge_id_set():
            t, h = self.literals(e)
            ls = frozenset([(0, n) for n in t] + [(1, n) for n in h])
            lits[e] = ls
            for x in ls:
                freq[x] = freq.get(x, 0) + 1
        if len(lits) < 2:
            return
        # rank: rarest literal first, ties broken by a run-independent key
        rank = {x: i for i, x in enumerate(sorted(freq, key=lambda x: (freq[x], x[0], _node_key(x[1]))))}
        order = sorted(lits, key=lambda e: (len(lits[e]), _edge_order(e)))
        index = {}
        universal = None
        for k, c in enumerate(order):
            if k % 64 == 0 and time.monotonic() > deadline:
                log('subsumption deletion stopped (time budget used)')
                return
            lc = lits[c]
            subsumer = universal
            if subsumer is None:
                for x in sorted(lc, key=rank.__getitem__):
                    for e in index.get(x, ()):
                        if lits[e] <= lc:
                            subsumer = e
                            break
                    if subsumer is not None:
                        break
            if subsumer is not None:
                # record the derivation of c from its subsumer as inference
                self.horn_coding.add_inferences([f"{self.type}:{subsumer}"], f"{self.type}:{c}")
                self.remove_hyperedge(c)
            elif self.may_subsume(c):
                if not lc:
                    universal = c
                else:
                    index.setdefault(min(lc, key=rank.__getitem__), []).append(c)
        return

    def backward_subsume(self, e):
        """Delete the clauses strictly subsumed by the (eligible) clause e; returns the names
        of their literals (their elimination costs change)."""
        touched = set()
        if not self.has_hyperedge_id(e) or not self.may_subsume(e):
            return touched
        t, h = self.literals(e)
        stars = [self._forward_star[n] for n in t] + [self._backward_star[n] for n in h]
        if not stars:
            return touched  # top <= bot: deleteRedundantEdges handles it
        for c in sorted(min(stars, key=len), key=_edge_order):
            if c == e:
                continue
            tc, hc = self.literals(c)
            if t <= tc and h <= hc:
                touched.update(tc)
                touched.update(hc)
                self.horn_coding.add_inferences([f"{self.type}:{e}"], f"{self.type}:{c}")
                self.remove_hyperedge(c)
        return touched

    # resolvent pairs examined exactly when the elimination cost of a name is computed; above
    # this, the product of the occurrence counts is used as an estimate
    ELIMINATION_COST_LIMIT = 4096
    # bounds on the work of the exact count: total width of the resolvents, and edges examined
    # by the subsumption tests; above them the non-tautological resolvents are counted
    ELIMINATION_WIDTH_LIMIT = 20000
    ELIMINATION_SUBSUMPTION_LIMIT = 20000

    def elimination_cost(self, A):
        """Number of resolvents on the concept name A (A-rule with every pair of a clause with A
        and a clause with not A) that eliminating A would add: not a tautology, not derived
        before, and not rejected by add_derived_clause (unusable definers, or subsumed by a
        clause of the hypergraph; such a subsumer does not contain A, as the resolvent does
        not, so it stays). Exact while the work is small (ELIMINATION_*_LIMIT; the decision
        does not depend on iteration orders, so the count is run-independent); otherwise the
        number of non-tautological resolvents, or the product of the occurrence counts if that
        is large. A name with one clause on each side (its elimination replaces two clauses by
        at most one) costs 0 or 1 without building the resolvent. Only the elimination order
        depends on this number, never the result (up to equivalence)."""
        e_pos = self._backward_star[A]
        e_neg = self._forward_star[A]
        if not e_pos or not e_neg:
            return 0
        if len(e_pos) * len(e_neg) > self.ELIMINATION_COST_LIMIT:
            return len(e_pos) * len(e_neg)
        pos = [self.literals(e) for e in e_pos]
        neg = [self.literals(e) for e in e_neg]

        # the premises are not tautologies (and tails never contain bottom, heads never top),
        # so the resolvent is one iff a name of one premise's tail occurs in the other
        # premise's head (A itself is in the tail of the negative and the head of the positive
        # premise, and in no other place)
        pairs = [(p, q) for p in pos for q in neg
                 if p[0].isdisjoint(q[1]) and len(q[0] & p[1]) == 1]
        if len(pairs) <= 1 and len(pos) == 1 and len(neg) == 1:
            if not pairs or (len(pos[0][0]) + len(pos[0][1]) + len(neg[0][0]) + len(neg[0][1]) > 64):
                return len(pairs)
        width = sum(len(p[0]) + len(p[1]) + len(q[0]) + len(q[1]) for p, q in pairs)
        if width > self.ELIMINATION_WIDTH_LIMIT:
            return len(pairs)
        work = 0
        seen = set()
        cost = 0
        for p, q in pairs:
            clause = self.canon_clause((p[0] | q[0]) - {A}, (p[1] | q[1]) - {A})
            tail, head = frozenset(clause[0]), frozenset(clause[1])
            if (tail, head) in seen:
                continue
            seen.add((tail, head))
            work += self.candidate_work(tail, head)
            if work > self.ELIMINATION_SUBSUMPTION_LIMIT:
                return len(pairs)
            if not self.rejects(tail, head):
                cost += 1
        return cost

    def eliminate_names(self, names):
        """Eliminate the concept names (A-rule, Davis-Putnam style: all resolvents on A are added,
        then the clauses with A are removed). The order does not change the result up to
        equivalence, but it can change the number of intermediate clauses exponentially, so it
        is chosen dynamically: next is the name with the fewest resolvents that would be added
        (elimination_cost) in the current clauses; the costs of the names sharing a clause with
        the eliminated one are recomputed after each step (a heap entry is pushed only if the
        cost changed). Ties: fewer occurrences, then the smaller id (deterministic).

        In a role-isolation graph pre[r], a singleton conflict not D derived on the way is
        propagated at once (propagate_singleton_conflicts)."""
        names = {n for n in names if self.has_node(n)}
        cost = {}
        heap = []

        def push(n):
            c = (self.elimination_cost(n), len(self._backward_star[n]) + len(self._forward_star[n]), n)
            if cost.get(n) != c:
                cost[n] = c
                heapq.heappush(heap, c)

        propagate = self.type != 'sub'
        if propagate:
            self.propagate_singleton_conflicts(
                [e for e in self._backward_star.get(-1, ()) if len(self.ftail(e)) == 1])
        for n in sorted(names):
            push(n)
        while heap:
            c = heapq.heappop(heap)
            n = c[2]
            if n not in names or cost.get(n) != c:
                continue  # eliminated, or a stale entry
            names.discard(n)
            touched = set()
            for e in self._forward_star[n] | self._backward_star[n]:
                touched.update(self.ftail(e))
                touched.update(self.fhead(e))
            new_edges = self.forget_one(n, None, None)
            self.remove_node(n)
            if propagate:
                touched |= self.propagate_singleton_conflicts(new_edges)
            for m in sorted(touched & names):
                if self.has_node(m):
                    push(m)
                else:
                    names.discard(m)
        return

    def propagate_singleton_conflicts(self, edges):
        """pre[r] graphs: for every singleton conflict not D among edges (and those derived
        from them), apply the r-Rule (pattern (a), n = 1) at once to every premise C u E s.D:
        its conclusion C subsumes the premise, which is deleted. Returns the names of the
        changed clauses.

        Interleaving these r-Rule steps with the elimination of the concept names (instead of
        applying them after it, in r_Res) keeps the saturation result: the r-Rule conclusions
        are consequences of the clauses, and a Davis-Putnam elimination of the remaining names
        from a clause set extended by consequences (minus subsumed clauses) yields a set with
        the same consequences over definers and roles; r_Res then saturates it as before, and
        its completeness for the conflicts (every entailed one is subsumed by a derived one)
        holds for any such name-free set. It avoids the product of the alternatives of a
        disjunction whose disjuncts each have an unsatisfiable existential restriction."""
        touched = set()
        queue = deque(sorted((e for e in edges if self.has_hyperedge_id(e)), key=_edge_order))
        while queue:
            e_neg = queue.popleft()
            if not self.has_hyperedge_id(e_neg) or self.fhead(e_neg) != {-1}:
                continue
            tail = self.ftail(e_neg)
            if len(tail) != 1:
                continue
            (D,) = tail
            if not self.is_definer(D):
                continue
            for node in self._exists_of(D):
                for p in sorted(self._backward_star.get(node, ()), key=_edge_order):
                    if not self.has_hyperedge_id(p):
                        continue
                    t, h = self.ftail(p), self.fhead(p)
                    new_id = self.add_derived_clause(t, h - {node},
                                                     [f"{self.type}:{e_neg}", f"{self.type}:{p}"])
                    if new_id is None:
                        # not added: present or subsumed (then the premise is subsumed too and
                        # is deleted), or derived before and deleted since, or with unusable
                        # definers (then the premise is kept; deleting it would be safe too)
                        clause = self.canon_clause(t, h - {node})
                        if clause is None or self.find_subsumer(*clause) is None:
                            continue
                    touched.update(t)
                    touched.update(h)
                    if self.has_hyperedge_id(p):
                        self.remove_hyperedge(p)
                    if new_id is not None:
                        touched |= self.backward_subsume(new_id)
                        if self.fhead(new_id) == {-1} and len(self.ftail(new_id)) == 1:
                            queue.append(new_id)
        return touched

    def _exists_of(self, D):
        # the existential role literals E s.D (s not in the signature) of the graph
        if self.definer_literals is not None:
            roles = {s for q, s in self.definer_literals.get(D, ()) if q == 'E'} - self.sig_r
        else:
            roles = self.r_appeared - self.sig_r
        return [n for n in (frozenset(['E', s, D]) for s in sorted(roles)) if n in self._backward_star]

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
        not D_1 u ... u not D_n. For every choice of premises C_k u list_nodes[k] the
        conclusion C_1 u ... u C_n u extra_head is added, unless it is redundant. Returns the
        ids of the new edges.

        A set L of literals is hopeless if it is a tautology, has definers that can never be
        used (unusable_definers) or is subsumed by an (eligible) clause of the hypergraph. Then
        every superset of L is hopeless too, and add_derived_clause would reject every
        conclusion containing L: a tautology is not added, nor a clause with unusable definers
        (that property is preserved by adding literals), nor a subsumed clause (forward
        subsumption: the subsuming clause stays and is used instead, which keeps the
        saturation complete; no clause is deleted while a scheme is applied). Every
        conclusion contains M = extra_head plus, for every position, the literals common to
        all its alternatives. So, without losing a non-redundant conclusion:
          1. if M is hopeless, nothing is added;
          2. an alternative a of a position is dropped if M | a is hopeless (every conclusion
             using a contains it). Dropping alternatives can only enlarge the common literals
             of a position, hence M, which can make further alternatives hopeless: repeated to
             a fixpoint; if a position has no alternative left, nothing is added (e.g. each
             alternative blocked by a different subsumer, or implication chains
             P_0, P_0 -> P_1, ..., not P_n spread over the positions);
          3. the conclusions are built position by position: the positions with a single
             alternative first, folded into one partial conclusion, then the others by
             increasing number of alternatives. A partial conclusion P is dropped if P | M is
             hopeless, and equal partial conclusions are merged and the partial conclusions
             kept subsumption-minimal: completing a weaker one adds the same residual
             literals, so its conclusions are subsumed by those of the stronger one (or, if the
             stronger one already used the premise that would be added, by that premise
             itself).
        One clause used at two positions j, k: the conclusion contains (C u L_j) - L_k and
        (C u L_k) - L_j, i.e. the whole premise, so it is subsumed by it and skipped. Only M,
        the alternatives and the current partial conclusions are stored (no table of suffix
        unions)."""
        # residual literals (tail, head) of the alternatives for every premise position
        alternatives = []
        for node in list_nodes:
            alts = []
            for e_k in sorted(self._backward_star.get(node, ()), key=_edge_order):
                t, h = self.literals(e_k)
                alts.append((e_k, t, h - {node}))
            if not alts:
                return set([])
            alternatives.append(alts)

        def common(alts):
            return (frozenset.intersection(*(a[1] for a in alts)),
                    frozenset.intersection(*(a[2] for a in alts)))

        def hopeless(tail, head):
            return (not tail.isdisjoint(head) or self.unusable_definers(tail)
                    or self.find_subsumer(tail, head) is not None)

        m_tail, m_head = set(), set(extra_head)
        for alts in alternatives:
            t, h = common(alts)
            m_tail |= t
            m_head |= h
        if hopeless(m_tail, m_head):
            return set([])
        changed = True
        while changed:
            changed = False
            for k, alts in enumerate(alternatives):
                if len(alts) == 1:
                    continue  # its literals are in M
                keep = [a for a in alts if not hopeless(m_tail | a[1], m_head | a[2])]
                if not keep:
                    return set([])
                if len(keep) < len(alts):
                    alternatives[k] = keep
                    t, h = common(keep)
                    if not (t <= m_tail and h <= m_head):
                        m_tail |= t
                        m_head |= h
                        if hopeless(m_tail, m_head):
                            return set([])
                        changed = True
        m_tail, m_head = frozenset(m_tail), frozenset(m_head)

        order = sorted(range(len(alternatives)), key=lambda k: (len(alternatives[k]), k))
        tail, head, premises = frozenset(), frozenset(extra_head), ()
        for k in order:
            if len(alternatives[k]) == 1:
                e_k, tail_k, head_k = alternatives[k][0]
                if e_k in premises:
                    return set([])
                tail, head, premises = tail | tail_k, head | head_k, premises + (e_k,)
        # partial conclusion (tail, head) -> premise edges used for it
        partial = {(tail, head): premises}
        for k in order:
            if len(alternatives[k]) == 1:
                continue
            nxt = {}
            for e_k, tail_k, head_k in alternatives[k]:
                for (tail, head), premises in partial.items():
                    if e_k in premises:
                        continue
                    new_tail, new_head = tail | tail_k, head | head_k
                    key = (new_tail, new_head)
                    if key in nxt:
                        continue
                    if hopeless(new_tail | m_tail, new_head | m_head):
                        continue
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
            if self._exists_by_role is not None:
                exists = self._exists_by_role.get(r, ())   # sorted by r_Res
            else:
                exists = sorted((n for n in self.get_node_set()
                                 if isinstance(n, frozenset) and 'E' in n and self.get_role(n) == r),
                                key=_node_key)
            tail = set(e_tail)
            for n in exists:
                if self.get_role_and_definer(n)[0] not in tail:
                    patterns.append([n] + forall_nodes)
        return patterns

    def r_Res_one_turn(self, e, roles=None):
        # r-Rule for every role r not in the signature (or in roles), with the clause
        # e = not D_1 u ... u not D_n
        updated_edges = set([])
        if not self.has_hyperedge_id(e) or not self.is_definer_clause(e):
            return updated_edges
        e_tail = sorted(self.get_hyperedge_tail(e))
        if roles is None:
            roles = self.r_appeared - self.sig_r
        for r in sorted(roles):
            for list_nodes in self.role_rule_premise_patterns(e_tail, r):
                updated_edges.update(self.apply_role_rule(list_nodes, e))
        return updated_edges

    def D_Elim_for_e(self, e, avaliable_r):
        # conD-Elim (Op1) with the clause e = not D_1 u ... u not D_n, for the roles in avaliable_r:
        #   from C_1 u Q r.D_1, C_j u A r.D_j (j >= 2) derive C_1 u ... u C_n u Q r.bot;
        #   E r.bot = bot is dropped, A r.bot is kept
        #
        # Forward subsumption (add_derived_clause and the look-ahead of apply_role_rule) may
        # skip a conclusion X that is subsumed only by a pure negative-definer clause K, although
        # D_ELim deletes every such K at the end of Op1 (step (ii)). This keeps gm* Sigma-
        # inseparable from O (audit round 3, conflict-free successor construction):
        #  1. Nothing is deleted before the final deletion. Let F be the clauses entering Op1,
        #     F+ those before the deletion, KK the pure negative-definer clauses of F+ and
        #     M = F+ \ KK (the result). For every processed scheme, every possible conclusion
        #     is present in F+, a tautology, or subsumed by a clause of F+ (possibly some K).
        #  2. Let I |= M refute a Sigma-axiom alpha. Build a tree-shaped J from copies of
        #     elements of I with the same concept names; a node keeps only a subset P of its
        #     definer labels in I that contains no K of KK (the root P = {}), so every K is
        #     true in J, and dropping definer labels only helps the clauses with not D.
        #  3. Take as successor obligations the role literals Q r.D true at the element in I,
        #     and process the conD-Elim steps in reverse chronological order. If all literals
        #     Q r.D_1, A r.D_2, ..., A r.D_m of a processed step are still selected and none can
        #     be unselected keeping the clauses present before that step true, each q_i is the
        #     only true literal of a clause C_i u q_i (distinct clauses), so the conclusion
        #     C_1 u ... u C_m u Q r.bot is false; but it is present, or subsumed by a present
        #     clause -- possibly a K, which is true by the choice of P. Contradiction, so some
        #     obligation can be unselected (without r-successors, A r.bot is true anyway).
        #  4. Realise the remaining obligations per role: copies of the original r-successors
        #     with the universal labels, and for each existential obligation a copy of a
        #     witness with its definer label; their label sets are conflict-free by 3; recurse.
        #     J is Sigma-bisimilar to I, J |= F and J does not satisfy alpha. So F |= alpha
        #     implies M |= alpha. For dm, every kept conclusion has its own Horn inference, and
        #     a skipped one is not needed by the argument above.
        updated_edges = set([])
        if not self.has_hyperedge_id(e) or not self.is_definer_clause(e):
            return updated_edges
        e_tail = sorted(self.get_hyperedge_tail(e))
        for r in sorted(avaliable_r):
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

    # backward subsumption during r_Res: after at least this many new clauses, and at least as
    # many as the hypergraph had at the previous pass (so O(log) passes in total)
    R_RES_SUBSUMPTION_MIN = 64

    def r_Res(self, new_edges=None):
        """Apply the r-Rule (roles not in the signature) with every clause not D_1 u ... u not Dn
        until nothing new is derived: conclusions may contain role literals that are premises
        of further steps. Returns the ids of all derived edges.

        Incremental: a worklist of conflicts (clauses not D_1 u ... u not D_n). Initially all
        of them; a derived conflict is added; and a conflict already processed is processed
        again when a clause with a role literal it can use as a premise is derived: Q r.D with
        D in the conflict (patterns (a), (b)), or E r.X when all its definers have A r.D
        (pattern (b)). Completeness: let c be a conflict and p_1, ..., p_n premises of one of
        its schemes, all present at the end. When c was processed for the last time, either
        all p_k were present -- then the conclusion was added, or redundant (tautology,
        subsumed by a clause present then, unusable definers, or derived before and deleted
        as subsumed), and a subsumer deleted later is subsumed by a clause present later --
        or some p_k was derived afterwards, and then c was put on the worklist again, a
        contradiction. A conflict deleted as subsumed by a conflict c' is covered by c' (every
        scheme of c contains one of c' with fewer premises). Backward subsumption is only an
        optimisation here; it runs after the saturation and in between when the hypergraph has
        grown enough (R_RES_SUBSUMPTION_MIN), not after every round. The roles tried for a
        conflict are those of its definers' role literals (the only ones with a pattern)."""
        roles = self.r_appeared - self.sig_r
        exists_by_role, definer_roles, universal = {}, {}, set()
        for n in self.get_node_set():
            if isinstance(n, frozenset):
                D, r = self.get_role_and_definer(n)
                if r not in roles:
                    continue
                definer_roles.setdefault(D, set()).add(r)
                if 'E' in n:
                    exists_by_role.setdefault(r, []).append(n)
                else:
                    universal.add((D, r))
        for r in exists_by_role:
            exists_by_role[r].sort(key=_node_key)
        self._exists_by_role = exists_by_role

        by_definer = {}           # definer -> conflicts containing it
        universal_for = {}        # role r -> conflicts whose definers all have A r.D
        queue, queued = deque(), set()

        def enqueue(c):
            if c not in queued:
                queued.add(c)
                queue.append(c)

        def register(c):
            tail = self.ftail(c)
            for D in tail:
                by_definer.setdefault(D, set()).add(c)
            for r in set.intersection(*(definer_roles.get(D, set()) for D in tail)) if tail else ():
                if all((D, r) in universal for D in tail):
                    universal_for.setdefault(r, set()).add(c)
            enqueue(c)

        conflicts = [e for e in self._backward_star.get(-1, ()) if self.is_definer_clause(e)]
        for c in sorted(conflicts, key=_edge_order):
            register(c)
        all_new = set([])
        added = 0
        threshold = max(self.R_RES_SUBSUMPTION_MIN, len(self._hyperedge_attributes))
        try:
            while queue:
                c = queue.popleft()
                queued.discard(c)
                if not self.has_hyperedge_id(c):
                    continue
                c_roles = set().union(*(definer_roles.get(D, set()) for D in self.ftail(c)))
                derived = self.r_Res_one_turn(c, c_roles)
                for d in sorted(derived, key=_edge_order):
                    all_new.add(d)
                    added += 1
                    if self.is_definer_clause(d):
                        register(d)
                        continue
                    for n in self.fhead(d):
                        if not isinstance(n, frozenset):
                            continue
                        D, r = self.get_role_and_definer(n)
                        if r not in roles:
                            continue
                        for c2 in sorted(by_definer.get(D, ()), key=_edge_order):
                            enqueue(c2)
                        if 'E' in n:
                            for c2 in sorted(universal_for.get(r, ()), key=_edge_order):
                                enqueue(c2)
                if added >= threshold:
                    self.deleteRedundantEdges()
                    added = 0
                    threshold = max(self.R_RES_SUBSUMPTION_MIN, len(self._hyperedge_attributes))
        finally:
            self._exists_by_role = None
        if all_new:
            self.deleteRedundantEdges()
        return all_new

    def resolution(self, new_edges):
        """Saturation used to compute D_Sigma(O) (paper, Lemma 1): all concept names are
        eliminated with the A-rule (Davis-Putnam style: all resolvents on A are added, then the
        clauses with A are removed; singleton conflicts are propagated on the way, see
        propagate_singleton_conflicts), and the r-Rule is applied until nothing new is derived.
        Afterwards every clause not D_1 u ... u not D_n entailed by the clauses is subsumed by a
        clause of this form in the hypergraph."""
        self.eliminate_names([n for n in self.get_node_set() if isinstance(n, int) and n > 0])

        self.deleteRedundantEdges()

        if self.has_node(-1):
            self.r_Res()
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
