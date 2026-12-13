"""Resolution on the clause hypergraph (role isolation, role and concept elimination, Op1, Op2).

Reproducibility (audit round 8): the results (gm*, gm, dm, statistics) depend on the input only,
not on Python's string-hash seed nor on the speed of the machine. Python iterates sets of strings
(definers, roles, edge ids "e1", "e2", ...) and of role literals in an order that changes from run
to run, and where several derivations give the same clause the first one is recorded (and dm is
traced from the recorded ones). So every iteration whose order can decide which derivation comes
first, which clauses are created first (halp numbers them in creation order, and many orders
below follow these ids), or how a bounded test spends its budget runs in a run-independent order:
edges by creation order (_edge_order), nodes by _node_key, definers and roles by name. Sets of
ints (concept ids, expression ids) iterate the same way for the same sequence of operations.
All budgets count work, never elapsed time; the user's --timeout is the only time-based
cancellation.
"""
# from halp.directed_hypergraph import DirectedHypergraph
import copy
import heapq
import itertools
from collections import deque

from .hypergraph_ont import Hypergraph_ont, _edge_order, _node_key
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


class Contradiction(Exception):
    """Raised in a role-isolation graph pre[r] when top <= bot is derived (see subH.resolution);
    args[0] is the id of its edge."""


class subH(Hypergraph_ont):
    def __init__(self, horn_ENCODE=None, type='sub'):
        super().__init__()
        self.r_appeared = set([])
        self.initial_size = 0
        self.nodes2degree = {}

        self.type = type
        self.derived_clauses = set([])
        # role-isolation sub-hypergraphs pre[r] only: definer -> set of (Q, role) of its role
        # literals Q role.D in cl(O) (see unusable_definers); None = no pruning. Here and below,
        # cl(O) stands for the clauses the graph is built from (the star module after
        # subsumption_minimal, see resolution.definer_metadata): they contain the clauses of the
        # graph, which is all the arguments below need
        self.definer_literals = None
        # pre[r] graphs only (see useless_definers): the role r of the graph, and definer ->
        # the definers of the tail of the clauses of cl(O) with its literal Q s.D (its parents)
        self.iso_role = None
        self.definer_parents = None
        # pre[r] graphs: the definers with a role literal under r in cl_Sigma(O) (only clauses
        # whose definers all belong to it can be exported, get_result); None = every definer
        # with a literal under r in cl(O)
        self.exportable_definers = None
        self._useless_cache = {}
        self._exist_parents_index = None
        # role -> existential role literals E role.D of the graph, while r_Res runs
        self._exists_by_role = None

        # role literals being eliminated by eliminate_roles (see doomed); None otherwise
        self._role_vars = None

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
        eligible, except top <= bot in a role-isolation sub-hypergraph pre[r]: there deriving it
        ends the saturation (resolution, Contradiction) and it is exported as the empty conflict
        (get_result), so it never acts as a subsumer in pre[r]. In the main sub-hypergraph
        top <= bot subsumes every clause (Theorems 4 and 5)."""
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
        is useless if (i) some definer of T has no literal under r in cl_Sigma(O)
        (exportable_definers; then no clause with T in its tail is accepted by get_result,
        which reads the literals of cl_Sigma(O) only, Def. 4 (i)) and (ii) for every role s and every
        pattern (a), (b) of role_rule_premise_patterns that T could have under s (judged from
        the literals of cl(O), a superset of those of the graph), Par(T) (resp. Par(T) |
        parents(X)) is unusable (_unusable_set) or itself useless (audit round 5: the same test
        one ancestor level up, recursively, within USELESS_WORK; a cut test counts as not
        useless), so every such conclusion is pruned by unusable_definers. Both
        conditions hold for every superset of T (a pattern of a superset contains a pattern of
        T: (a) with E s.D_i, D_i in T, is (a) for T; with D_i not in T it is (b) for T with
        X = D_i; (b) stays (b); and supersets of unusable sets are unusable, of useless sets
        useless, by induction on the recursion). Hence, as for unusable tails,
        the descendants of a clause with a useless tail have useless tails, are never accepted,
        and only yield pruned conclusions when used as e_neg; a clause with a useless tail
        subsumes only clauses with useless tails. Not deriving them changes neither the
        accepted conflicts nor the inferences and subsumptions of the other clauses.
        Example: A <= E r.(E s.W), B <= E r.(A s.X1 n A s.Y1 n ...): every s-conflict of the
        A s.X_i definers needs E s.D_W, whose parent P (under E r) and their parent Q (under
        E r) form the unusable pair {P, Q}: the two r-successors may differ. The same holds for
        A <= E r.(E r.W), B <= E r.(A r.X1 n ...) in pre[r]: the inner literals under r are not
        in cl_Sigma(O) (their parents occur under the forgotten r), so (i) holds for them; their
        conflicts are still derived where a rule can consume them ((ii) judges the internal
        r-Rule steps from all literals of cl(O)). One level deeper: A <= E r.(E s.(E t.W)),
        B <= E r.(A s.(A t.X1 n A t.Y1 n ...)): the t-conflicts have the parents {P, Q} (E s, A s:
        usable), whose parents (two E r) are unusable, so {P, Q} is useless and so are they."""
        if self.iso_role is None or self.definer_parents is None:
            return False
        return self._useless(frozenset(definers), 0)[0]

    # bound of the test of useless_definers on parent sets: parent sets computed per graph
    # (beyond it a set counts as not useless). There is no bound on the nesting depth (audit
    # round 6: a bound of 16 levels gave up on a chain of 17 nested restrictions, and the
    # concept elimination built 2^n useless conflicts): the test is iterative, and an
    # exact result is cached per graph.
    USELESS_WORK = 20000

    def _useless(self, T, depth=0):
        """(useless_definers(T), exact): exact is False if the test was cut (work, or a set
        already under test: pattern (b) adds the parents of an arbitrary X, so the parent sets
        need not climb); then the result is False, a conservative answer, not cached. The test
        is recursive (one level of parent sets per step) but runs on an explicit stack, so the
        nesting depth is not limited by Python's recursion: _useless_steps yields the parent
        sets whose test it needs."""
        cache = self._useless_cache
        res = cache.get(T)
        if res is not None:
            return res, True
        active = {T}
        stack = [(T, self._useless_steps(T))]
        answer = None
        while stack:
            S, steps = stack[-1]
            try:
                bound = steps.send(answer)
            except StopIteration as stop:
                res, exact = stop.value
                stack.pop()
                active.discard(S)
                if exact or res:
                    cache[S] = res
                answer = (res, exact)
                continue
            res = cache.get(bound)
            if res is not None:
                answer = (res, True)
                continue
            budget = self.__dict__.setdefault('_useless_work', self.USELESS_WORK)
            if budget <= 0 or bound in active:
                answer = (False, False)
                continue
            self._useless_work = budget - 1
            active.add(bound)
            stack.append((bound, self._useless_steps(bound)))
            answer = None
        return answer

    def _useless_steps(self, T):
        # generator: the test of useless_definers for T one level up; yields each parent set
        # bound whose test it needs and receives (useless(bound), exact); returns (res, exact)
        lits = self.definer_literals
        r0 = self.iso_role
        if self.exportable_definers is not None:
            if T <= self.exportable_definers:
                return False, True  # could be exported for r0
        elif all(any(r == r0 for _, r in lits.get(D, ())) for D in T):
            return False, True  # could be exported for r0
        par = frozenset().union(*(self.definer_parents.get(D, frozenset()) for D in T))
        exact = True
        roles = None
        for D in T:
            rs = {r for _, r in lits.get(D, ())}
            roles = rs if roles is None else roles & rs
        for s in sorted(roles or ()):
            non_universal = [D for D in T if ('A', s) not in lits[D]]
            bounds = ()
            if len(non_universal) <= 1:
                # pattern (a): E s.D_i for the definer(s) of T allowed to be existential
                cands = non_universal or list(T)
                if any(('E', s) in lits[D] for D in cands):
                    bounds = (par,)
            if not non_universal:
                # pattern (b): any E s.X with X not in T
                bounds = itertools.chain(bounds, (par | parents for parents, Xs in self._exist_parents(s).items()
                                                  if any(X not in T for X in Xs)))
            for bound in bounds:
                # can a clause with the definers bound in its tail be consumed or exported? Not
                # if bound is unusable, or useless itself (audit round 5: the test one ancestor
                # level up, and so on)
                if len(bound) > 1 and self._unusable_set(bound):
                    continue
                if not bound:
                    return False, exact
                res, ex = yield bound
                exact = exact and ex
                if not res:
                    return False, exact
        return True, True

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
                or self.unusable_definers(tail) or self.find_subsumer(tail, head) is not None
                or self.doomed(tail, head))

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
        if self.unusable_definers(tail) or self.find_subsumer(tail, head) is not None \
                or self.doomed(tail, head, deep=True):
            return None
        self.add_hyperedge(tail, head)
        new_id = self.get_hyperedge_id(tail, head)
        self.horn_coding.add_inferences(pre_edges, f"{self.type}:{new_id}")
        if self.type != 'sub' and tail == {0} and head == {-1}:
            raise Contradiction(new_id)
        return new_id

    # bound on the clauses with a role literal examined by doomed for its common literals
    DOOMED_STAR_LIMIT = 256
    # subsumption tests of the deeper look-ahead of doomed beyond its first pass over the
    # alternatives and its first pair of positions (see doomed)
    DOOMED_TEST_LIMIT = 128

    def doomed(self, tail, head, deep=False):
        """eliminate_roles only: True if every clause without role literals that the clause
        tail -> head can lead to is redundant, so it need not be added (the look-ahead of
        apply_role_rule, for the Davis-Putnam elimination of the role literals).

        Role literals occur positively in the clauses of the graph and negatively in the
        constraints and their resolvents, and only role literals are resolved upon. So every
        resolvent keeps all other literals of its premises, and a resolvent with a positive
        role literal q keeps the other literals of a clause C u q present now (it descends from
        one). Hence every role-free descendant of tail -> head contains its other literals M
        plus, for every negative role literal not q of it, the other literals a (alternative)
        of some present clause C u q (possibly one clause for several q). A set L of role-free
        literals is hopeless if it is a tautology or subsumed by a clause (role-free, as L is;
        it or a stronger one stays, or it is deleted together with all clauses with a definer
        that nothing refers to any more, prune_unreferenced, which then deletes those
        descendants too); supersets of hopeless sets are hopeless. The clause adds nothing to
        the projection (the Davis-Putnam results of the clauses with and without it are
        equivalent) if some not q has no clause with q (then the clause is deleted when q is
        eliminated), or M with the literals common to the alternatives of every not q is
        hopeless. With deep (add_derived_clause; not for the cost estimates), also, as steps 2
        and 2b of apply_role_rule: an alternative a with M | a hopeless is dropped (no
        non-redundant descendant uses it), which can enlarge the common literals (to a
        fixpoint); the clause is doomed if a not q has no alternative left, or if two not q, q'
        have no pair of alternatives a, a' with M | a | a' not hopeless (audit round 5: e.g. the
        constraint not E r.Y u not A r.Z u not A r.X_1 u ... u not A r.X_n of a conflict, with
        U_j -> E r.Y, V_k -> A r.Z and U_j n V_k <= bot for all j, k: without the test, the
        elimination of the A r.X_i, two alternatives each, built 2^n intermediate clauses).
        Positions with more alternatives are tried first. The budget of subsumption tests is
        proportional to the input of the tests (an optimisation only: when it is used up the
        clause is kept): the first pass over the alternatives (one test per alternative just
        collected) and the complete test of the first pair of positions (at most a * a' tests
        for a and a' alternatives, which is the number of clauses that eliminating these two
        literals would make from this clause) are always done, further passes and pairs share
        DOOMED_TEST_LIMIT more tests each (audit round 6: a fixed bound of 128 tests gave up on
        12 x 11 incompatible alternatives, or on more than 128 alternatives in all). The pair test
        has its own budget, so it is done even when the passes used theirs up (audit round 7);
        its first pair is that of the two largest positions left."""
        rv = self._role_vars
        if not rv:
            return False
        neg = [n for n in tail if n in rv]
        if not neg:
            return False
        m_tail = {n for n in tail if n not in rv and n != 0}
        m_head = {n for n in head if n not in rv and n != -1}
        positions = []
        for q in sorted(neg, key=_node_key):
            star = self._backward_star.get(q)
            if not star:
                return True
            if len(star) > self.DOOMED_STAR_LIMIT:
                continue
            ct = ch = None
            alts = set()
            for e in star:
                t, h = self.literals(e)
                t = frozenset(n for n in t if n not in rv)
                h = frozenset(n for n in h if n not in rv)
                alts.add((t, h))
                ct = t if ct is None else ct & t
                ch = h if ch is None else ch & h
            m_tail |= ct
            m_head |= ch
            if len(alts) > 1:
                # (a total order: the side of the literals breaks the remaining ties)
                positions.append(sorted(alts, key=lambda a: (len(a[0]) + len(a[1]),
                                                             sorted(map(_node_key, a[0] | a[1])),
                                                             sorted(map(_node_key, a[0])))))
        if m_tail & m_head or self.find_subsumer(m_tail, m_head) is not None:
            return True
        if not deep or not positions:
            return False

        # the positions with the most alternatives first (they multiply the intermediate
        # clauses most); run-independent order, so the bounded tests are too
        positions.sort(key=lambda alts: -len(alts))
        budget = [self.DOOMED_TEST_LIMIT + sum(len(alts) for alts in positions)]

        def hopeless(t, h):
            # None if the budget is used up
            if budget[0] <= 0:
                return None
            budget[0] -= 1
            return not t.isdisjoint(h) or self.find_subsumer(t, h) is not None

        changed = True
        while changed:
            changed = False
            for k, alts in enumerate(positions):
                keep = [a for a in alts if hopeless(m_tail | a[0], m_head | a[1]) is not True]
                if not keep:
                    return True
                if len(keep) < len(alts):
                    positions[k] = keep
                    t = frozenset.intersection(*(a[0] for a in keep))
                    h = frozenset.intersection(*(a[1] for a in keep))
                    if not (t <= m_tail and h <= m_head):
                        m_tail |= t
                        m_head |= h
                        if m_tail & m_head or self.find_subsumer(m_tail, m_head) is not None:
                            return True
                        changed = True
            if budget[0] <= 0:
                # the fixpoint budget is used up: keep the untested alternatives (hopeless
                # returned None for them) and go on with the pair test, which has its own budget
                # (audit round 7: returning here skipped the complete first-pair test)
                break
        positions = [alts for alts in positions if len(alts) > 1]
        positions.sort(key=lambda alts: -len(alts))     # stable: run-independent order
        budget[0] = self.DOOMED_TEST_LIMIT + (len(positions[0]) * len(positions[1]) if len(positions) > 1 else 0)
        for j in range(len(positions)):
            for k in range(j + 1, len(positions)):
                compatible = False
                for a in positions[j]:
                    for b in positions[k]:
                        res = hopeless(m_tail | a[0] | b[0], m_head | a[1] | b[1])
                        if res is None:
                            return False
                        if not res:
                            compatible = True
                            break
                    if compatible:
                        break
                if not compatible:
                    return True
        return False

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
        # forget one node A. The premise pairs are taken in creation order (run-independent):
        # of equal resolvents, the first derivation is recorded (add_derived_clause), and the
        # order of the new edges fixes their ids, hence everything that is ordered by them
        e_forward = sorted(self.get_forward_star(A), key=_edge_order)
        e_backward = sorted(self.get_backward_star(A), key=_edge_order)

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

    # bound on the work of one deleteRedundantEdges pass: subset tests plus clauses visited
    SUBSUMPTION_WORK_LIMIT = 50_000_000

    def deleteRedundantEdges(self, work_limit=None):
        """Delete the clauses subsumed by another (eligible, see may_subsume) clause. This is only
        an optimisation, so it stops (keeping the remaining clauses) once its work bound is used
        up: work_limit (default SUBSUMPTION_WORK_LIMIT) subset tests and visited clauses. A count
        of steps, not elapsed time (audit round 8: a 10-second budget made the clauses kept, and
        so the recorded proofs and dm, depend on the speed and load of the machine); the user's
        --timeout is the only time-based cancellation.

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
        size, or clauses without a common literal, are not compared at all: the clauses of one
        size are compared with the indexed smaller ones and among themselves only for
        equality (hashing), and indexed after their whole batch."""
        work = self.SUBSUMPTION_WORK_LIMIT if work_limit is None else work_limit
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
        k = 0
        while k < len(order):
            # one batch of clauses of equal size: compared with the (strictly smaller) indexed
            # clauses and, for equality, with each other by hashing; indexed afterwards
            size = len(lits[order[k]])
            equal, batch = {}, []
            while k < len(order) and len(lits[order[k]]) == size:
                c = order[k]
                work -= 1
                if work < 0:
                    log('subsumption deletion stopped (work bound used)')
                    return
                k += 1
                lc = lits[c]
                subsumer = universal if universal is not None else equal.get(lc)
                if subsumer is None:
                    for x in sorted(lc, key=rank.__getitem__):
                        candidates = index.get(x, ())
                        work -= len(candidates)
                        for e in candidates:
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
                        equal[lc] = c
                        batch.append(c)
            for c in batch:
                index.setdefault(min(lits[c], key=rank.__getitem__), []).append(c)
        return

    def backward_subsume(self, e, removed=None):
        """Delete the clauses strictly subsumed by the (eligible) clause e; returns the names
        of their literals (their elimination costs change). The heads of the deleted clauses
        are appended to the list removed (if given)."""
        touched = set()
        if not self.has_hyperedge_id(e) or not self.may_subsume(e):
            return touched
        t, h = self.literals(e)
        stars = [self._forward_star[n] for n in t] + [self._backward_star[n] for n in h]
        if not stars:
            return touched  # top <= bot: deleteRedundantEdges handles it
        # (the victims are collected first and only they are sorted: the deletion order does
        # not matter, and sorting the whole star for every new clause would dominate)
        victims = []
        for c in min(stars, key=len):
            if c != e:
                tc, hc = self.literals(c)
                if t <= tc and h <= hc:
                    victims.append(c)
        for c in sorted(victims, key=_edge_order):
            tc, hc = self.literals(c)
            touched.update(tc)
            touched.update(hc)
            if removed is not None:
                removed.append(hc)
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
        # (in creation order: the bounded tests of unusable_definers share a budget, so the order
        # of the tests must be run-independent)
        pos = [self.literals(e) for e in sorted(e_pos, key=_edge_order)]
        neg = [self.literals(e) for e in sorted(e_neg, key=_edge_order)]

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

    def prune_joint_resolvents(self, names):
        """Look ahead at the two most expensive single-positive disjuncts G,H of
        a wide clause C u G u H before cheaper pivots multiply it. If no clause
        contains both negatives, eliminating G then H replaces their clauses by
        exactly C u B_i u F_j for not G u B_i and not H u F_j. When all are
        tautologies or subsumed (necessarily by pivot-free clauses), dropping the
        common clause gives the same projection: both names then occur only
        negatively. This is ordinary concept forgetting with no new proof needed
        for gm, gm* or dm. An inconclusive test leaves the graph untouched.
        """
        for e in sorted(self._hyperedge_attributes, key=_edge_order):
            if len(self.fhead(e)) < 3:
                continue
            pivots = [n for n in self.fhead(e) & names
                      if len(self._backward_star[n]) == 1 and len(self._forward_star[n]) > 1]
            if len(pivots) < 3:
                continue
            g, h = sorted(pivots, key=lambda n: (-len(self._forward_star[n]), n))[:2]
            gs, hs = self._forward_star[g], self._forward_star[h]
            if len(gs) * len(hs) > self.ELIMINATION_COST_LIMIT or not gs.isdisjoint(hs):
                continue
            for i, j in product(sorted(gs, key=_edge_order), sorted(hs, key=_edge_order)):
                t = (self.ftail(e) | self.ftail(i) | self.ftail(j)) - {g, h}
                u = (self.fhead(e) | self.fhead(i) | self.fhead(j)) - {g, h}
                if t.isdisjoint(u) and self.find_subsumer(t, u) is None:
                    break
            else:
                self.remove_hyperedge(e)

    def eliminate_names(self, names):
        """Eliminate the concept names (A-rule, Davis-Putnam style: all resolvents on A are added,
        then the clauses with A are removed). The order does not change the result up to
        equivalence, but it can change the number of intermediate clauses exponentially, so it
        is chosen dynamically: next is the name with the fewest resolvents that would be added
        (elimination_cost) in the current clauses; the costs of the names sharing a clause with
        the eliminated one are recomputed after each step (a heap entry is pushed only if the
        cost changed). Ties: fewer occurrences, then the smaller id (deterministic).

        In a role-isolation graph pre[r], a singleton conflict not D derived on the way is
        propagated at once (propagate_singleton_conflicts).

        In the main graph (after role elimination), the clauses subsumed by a new resolvent
        are deleted at once, and so are the clauses with not D once no clause has a literal
        Q r.D any more (prune_unreferenced): e.g. a derived A <= bot deletes A <= E r.D_i and
        then the clauses of D_i, before the names of those clauses are eliminated. Both keep
        the clause set Sigma-inseparable (as simplify before the elimination: subsumption keeps
        it equivalent, and a definer occurring only negatively can be read as empty). Not in
        pre[r]: there a conflict with D can be exported although nothing refers to D."""
        names = {n for n in names if self.has_node(n)}
        cost = {}
        heap = []

        def push(n):
            # (names may also be role literals, see eliminate_roles: _node_key orders all nodes)
            c = (self.elimination_cost(n), len(self._backward_star[n]) + len(self._forward_star[n]),
                 _node_key(n), n)
            if cost.get(n) != c:
                cost[n] = c
                heapq.heappush(heap, c)

        propagate = self.type != 'sub' and self._role_vars is None
        collect = self.type == 'sub' and self._role_vars is None
        if propagate:
            self.propagate_singleton_conflicts(
                [e for e in self._backward_star.get(-1, ()) if self._is_conflict_tail(self.ftail(e))])
        elif collect:
            self.prune_joint_resolvents(names)
            self.delete_unreachable(names)
        work = 0
        for n in sorted(names, key=_node_key):
            push(n)
        while heap:
            c = heapq.heappop(heap)
            n = c[3]
            if n not in names or cost.get(n) != c:
                continue  # eliminated, or a stale entry
            names.discard(n)
            touched = set()
            removed = []
            for e in self._forward_star[n] | self._backward_star[n]:
                touched.update(self.ftail(e))
                touched.update(self.fhead(e))
                removed.append(self.fhead(e))
            new_edges = self.forget_one(n, None, None)
            self.remove_node(n)
            if propagate:
                touched |= self.propagate_singleton_conflicts(new_edges)
            elif self.type == 'sub':
                for e in sorted(new_edges, key=_edge_order):
                    touched |= self.backward_subsume(e, removed)
                touched |= self.prune_unreferenced(removed)
                if collect:
                    # the reachability pass costs one scan of the clauses: run it once the
                    # clauses added and deleted since the last one are as many as there are
                    # clauses (amortised linear in the work of the elimination)
                    work += len(new_edges) + len(removed)
                    if work >= max(self.COLLECT_MIN_WORK, len(self._hyperedge_attributes)):
                        work = 0
                        touched |= self.delete_unreachable(names)
            for m in sorted(touched & names, key=_node_key):
                if self.has_node(m):
                    push(m)
                else:
                    names.discard(m)
        return

    # minimal work (clauses added and deleted) between two reachability passes of
    # eliminate_names in the main graph
    COLLECT_MIN_WORK = 64

    def delete_unreachable(self, names):
        """Main graph, during the elimination of the concept names names (audit round 5):
        delete the clauses with a negative symbol that is not reachable, where the symbols are
        the definers and the names still to be eliminated (not in the signature), and a symbol
        is reachable if a kept clause has it positively (a name in its head, or the definer of
        a role literal Q r.D of its head); a clause is kept iff all its negative symbols are
        reachable (least fixpoint, from the clauses without negative symbols). This also
        deletes cycles referred to only from within, e.g. L <= E r.D, D <= L once the clause
        A <= E r.D' with D' <= L outside is subsumed by A <= bot, which prune_unreferenced
        (no literal Q r.D left at all) does not see, and which the elimination would expand
        first (Definition 6, step 2, generalised to forgotten names).

        Sigma-inseparable (as delete_unreferenced_definers): the kept clauses are a subset, and a
        model of them becomes a model of all clauses by interpreting every unreachable symbol
        as empty: a kept clause contains no unreachable symbol (its negative ones are
        reachable, its positive ones become reachable), and every deleted clause contains not X
        for an unreachable X. The symbols are not in the signature, and their elimination
        (eliminate_names) or their replacement by C_D (gm) follows. Returns the names of the
        literals of the deleted clauses."""
        names = {n for n in names if self.has_node(n)}
        reachable, need, waiting, queue = set(), {}, {}, []
        for e in self._hyperedge_attributes:
            ds = {n for n in self.ftail(e) if n in names or self.is_definer(n)}
            if ds:
                need[e] = len(ds)
                for d in ds:
                    waiting.setdefault(d, []).append(e)
            else:
                queue.append(e)
        while queue:
            e = queue.pop()
            for n in self.fhead(e):
                if isinstance(n, frozenset):
                    n = self.get_role_and_definer(n)[0]
                elif n not in names:
                    continue
                if n not in reachable:
                    reachable.add(n)
                    for c in waiting.pop(n, ()):
                        need[c] -= 1
                        if need[c] == 0:
                            queue.append(c)
        touched = set()
        for e in sorted((e for e, k in need.items() if k > 0), key=_edge_order):
            touched.update(self.ftail(e))
            touched.update(self.fhead(e))
            self.remove_hyperedge(e)
        return touched

    def prune_unreferenced(self, heads):
        """Main graph: delete the clauses with not D for every definer D of a role literal of
        the given heads (of deleted clauses) that no clause contains any more (Definition 6,
        step 2: D is read as empty), and so on for the heads of those clauses. Returns the
        names of the deleted clauses' literals."""
        touched = set()
        stack = [n for h in heads for n in h if isinstance(n, frozenset)]
        while stack:
            q = stack.pop()
            if self._backward_star.get(q):
                continue
            D = self.get_concept(q)
            if not self.has_node(D) or any(self._backward_star.get(x) for x in self.D2QrD.get(D, ())):
                continue
            for e in sorted(self._forward_star.get(D, ()), key=_edge_order):
                touched.update(self.ftail(e))
                touched.update(self.fhead(e))
                stack.extend(n for n in self.fhead(e) if isinstance(n, frozenset))
                self.remove_hyperedge(e)
        return touched

    def propagate_singleton_conflicts(self, edges):
        """pre[r] graphs: apply the r-Rule at once with the conflicts among edges (and those
        derived from them) whose conclusions subsume a premise:
          (a) a conflict not D_1 u ... u not D_k (k >= 1) with a definer D = D_i such that
              every other D_j has an unconditional universal top <= A s.D_j, with every premise
              C u E s.D and the k - 1 clauses top <= A s.D_j as the universal premises (pattern
              (a) of role_rule_premise_patterns): its conclusion C subsumes the premise (for
              k = 1 a singleton conflict not D; audit round 6: also for k > 1, e.g. X_i <= E s.Y_i,
              top <= A s.(not Y_i): the conflict not D_(Y_i) u not D_(not Y_i));
          (b) a conflict not D_1 u ... u not D_k (k >= 1) all of whose definers have an
              unconditional universal top <= A s.D_i (s has no successor at all: it would be in
              every D_i), with every premise C u E s.X, any X, and the k clauses top <= A s.D_i
              as the universal premises (pattern (b) of role_rule_premise_patterns if X is not
              among the D_i, pattern (a) otherwise; the universal premises add nothing): its
              conclusion C subsumes the premise.
        (a) and (b) are also checked when a clause top <= A s.D is added (with the conflicts
        containing D).
        The subsumed premises are deleted. Returns the names of the changed clauses.

        Interleaving these r-Rule steps with the elimination of the concept names (instead of
        applying them after it, in r_Res) keeps the saturation result: the r-Rule conclusions
        are consequences of the clauses, and a Davis-Putnam elimination of the remaining names
        from a clause set extended by consequences (minus subsumed clauses) yields a set with
        the same consequences over definers and roles; r_Res then saturates it as before, and
        its completeness for the conflicts (every entailed one is subsumed by a derived one)
        holds for any such name-free set. It avoids the product of the alternatives of a
        disjunction whose disjuncts each have an unsatisfiable existential restriction, also
        when the successors are excluded only jointly (top <= A s.P, top <= A s.Q, P n Q <= bot:
        the conflict not D_P u not D_Q; audit round 5)."""
        touched = set()
        queue = deque(sorted((e for e in edges if self.has_hyperedge_id(e)), key=_edge_order))
        while queue:
            e = queue.popleft()
            if not self.has_hyperedge_id(e):
                continue
            jobs = []   # (role literal to remove, premises besides the clause containing it)
            tail, head = self.ftail(e), self.fhead(e)
            if head == {-1} and self._is_conflict_tail(tail):
                missing = {}
                for D in sorted(tail):
                    for node in self._exists_of(D):
                        s = self.get_role(node)
                        if s not in missing:
                            missing[s] = self._universal_cover(tail, s)
                        univs, without = missing[s]
                        if without == [D]:
                            jobs.append((node, [e] + univs))
                for s in self._common_universal_roles(tail):
                    univs = self._unconditional_universals(tail, s)
                    if univs is not None:
                        jobs += [(node, [e] + univs) for node in self._exists_of_role(s)]
            elif tail == {0} and len(head) == 1:
                (node,) = head
                if not (isinstance(node, frozenset) and 'A' in node):
                    continue
                D, s = self.get_role_and_definer(node)
                if s in self.sig_r or not self.has_node(D):
                    continue
                for c in sorted(self._forward_star.get(D, ()), key=_edge_order):
                    c_tail = self.ftail(c)
                    if self.fhead(c) != {-1} or not self._is_conflict_tail(c_tail):
                        continue
                    univs, without = self._universal_cover(c_tail, s)
                    if not without:
                        jobs += [(n, [c] + univs) for n in self._exists_of_role(s)]
                    elif len(without) == 1:
                        n = frozenset(['E', s, without[0]])
                        if self._backward_star.get(n):
                            jobs.append((n, [c] + univs))
            for node, premises in jobs:
                pre = [f"{self.type}:{x}" for x in premises]
                targets = [p for p in sorted(self._backward_star.get(node, ()), key=_edge_order)
                           if p not in premises]
                if len(targets) > 1 and len(pre) > 1:
                    # one Horn atom for the premises shared by all conclusions (the conflict and
                    # its universal cover), as in apply_role_rule: recording them with every
                    # conclusion stored |targets| x |premises| references (audit round 7). The
                    # atom is derived exactly from these premises, so every conclusion keeps the
                    # same grounded proofs and proof-tree costs
                    self._scheme_atoms = getattr(self, '_scheme_atoms', 0) + 1
                    atom = f"{self.type}:scheme{self._scheme_atoms}"
                    self.horn_coding.add_inferences(pre, atom)
                    pre = [atom]
                for p in targets:
                    if not self.has_hyperedge_id(p):
                        continue
                    t, h = self.ftail(p), self.fhead(p)
                    new_id = self.add_derived_clause(t, h - {node}, pre + [f"{self.type}:{p}"])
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
                        nt, nh = self.ftail(new_id), self.fhead(new_id)
                        if (nh == {-1} and self._is_conflict_tail(nt)) or (nt == {0} and len(nh) == 1):
                            queue.append(new_id)
        return touched

    def _is_conflict_tail(self, tail):
        # the tail of a conflict not D_1 u ... u not D_k (k >= 1)?
        return bool(tail) and all(self.is_definer(n) for n in tail)

    def _common_universal_roles(self, tail):
        # the roles s (not in the signature) with a literal A s.D in the graph for every D of tail
        roles = None
        for D in tail:
            rs = set(self._universal_roles(D))
            roles = rs if roles is None else roles & rs
            if not roles:
                return []
        return sorted(roles)

    def _unconditional_universals(self, tail, s):
        # the ids of the clauses top <= A s.D for all D of tail, or None if one is missing
        univs = []
        for D in sorted(tail):
            node = frozenset(['A', s, D])
            if not self.has_hyperedge({0}, {node}):
                return None
            univs.append(self.get_hyperedge_id({0}, {node}))
        return univs

    def _universal_cover(self, tail, s):
        # (ids of the clauses top <= A s.D present for D in tail, the other D of tail)
        univs, without = [], []
        for D in sorted(tail):
            node = frozenset(['A', s, D])
            if self.has_hyperedge({0}, {node}):
                univs.append(self.get_hyperedge_id({0}, {node}))
            else:
                without.append(D)
        return univs, without

    def _exists_of(self, D):
        # the existential role literals E s.D (s not in the signature) of the graph
        if self.definer_literals is not None:
            roles = {s for q, s in self.definer_literals.get(D, ()) if q == 'E'} - self.sig_r
        else:
            roles = self.r_appeared - self.sig_r
        return [n for n in (frozenset(['E', s, D]) for s in sorted(roles)) if n in self._backward_star]

    def _universal_roles(self, D):
        # the roles s (not in the signature) of the universal role literals A s.D of the graph
        if self.definer_literals is not None:
            roles = {s for q, s in self.definer_literals.get(D, ()) if q == 'A'} - self.sig_r
        else:
            roles = self.r_appeared - self.sig_r
        return [s for s in sorted(roles) if frozenset(['A', s, D]) in self._backward_star]

    def _exists_of_role(self, s):
        # the existential role literals E s.X (any X) of the clauses of the graph
        return sorted((n for n, star in self._backward_star.items()
                       if star and isinstance(n, frozenset) and 'E' in n and self.get_role(n) == s),
                      key=_node_key)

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
          2b. an alternative a of a position is dropped if some other position has no
             alternative b (of another premise clause) with M | a | b not hopeless
             (_pairwise_support; e.g. two positions whose alternatives are pairwise
             incompatible, which 2. cannot see); then 2. again, to a fixpoint;
          3. the conclusions are built position by position: the positions with a single
             alternative first, folded into one partial conclusion, then the others in the
             order below. A partial conclusion P is dropped if P | M is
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
        # mandatory-literal fixpoint (2.), then pairwise support (2b.), until nothing changes
        pair_budget = [self.PAIRWISE_SUPPORT_LIMIT]
        hopeless_pairs = set()
        while True:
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
            removed = self._pairwise_support(alternatives, m_tail, m_head, hopeless, hopeless_pairs,
                                             pair_budget)
            if removed is None:
                return set([])
            if not removed:
                break
            for alts in alternatives:
                t, h = common(alts)
                m_tail |= t
                m_head |= h
            if hopeless(m_tail, m_head):
                return set([])
        m_tail, m_head = frozenset(m_tail), frozenset(m_head)

        def priority(k):
            # Try positions whose choices interact with other clauses before multiplying
            # out private choices. E.g. blockers U_i n V_j n W_k <= bot can rule out all
            # triples even though every pair has support. Only permutes the same product:
            # the subsumption argument in step 3 holds for any order, with the actual
            # premises still recorded for each conclusion.
            alts = alternatives[k]
            if len(alts) == 1:
                return (0, 1)
            shared = any(len(self._forward_star[n]) + len(self._backward_star[n]) > 1
                         for _, t, h in alts for n in (t - m_tail) | (h - m_head))
            return (1 if shared else 2, len(alts))

        order = sorted(range(len(alternatives)), key=priority)
        # the single-alternative positions: their premises (base) are in every conclusion, and
        # are stored once, not in every partial conclusion (audit round 6: m conclusions with
        # n common premises stored m x n premise references)
        tail, head, base, base_set = set(), set(extra_head), [], set()
        for k in order:
            if len(alternatives[k]) == 1:
                e_k, tail_k, head_k = alternatives[k][0]
                if e_k in base_set:
                    return set([])
                tail |= tail_k
                head |= head_k
                base.append(e_k)
                base_set.add(e_k)
        # partial conclusion (tail, head) -> premise edges used for it besides base
        partial = {(frozenset(tail), frozenset(head)): ()}
        for k in order:
            if len(alternatives[k]) == 1:
                continue
            nxt = {}
            # the keys of nxt by number of literals: a strict subsumer is strictly smaller, and
            # distinct partial conclusions of equal size are not compared
            by_size = {}
            for e_k, tail_k, head_k in alternatives[k]:
                if e_k in base_set:
                    continue
                for (tail, head), premises in partial.items():
                    if e_k in premises:
                        continue
                    new_tail, new_head = tail | tail_k, head | head_k
                    key = (new_tail, new_head)
                    if key in nxt:
                        continue
                    if hopeless(new_tail | m_tail, new_head | m_head):
                        continue
                    size = len(new_tail) + len(new_head)
                    if any(t <= new_tail and h <= new_head
                           for sz, keys in by_size.items() if sz < size for (t, h) in keys):
                        continue
                    for sz, keys in by_size.items():
                        if sz > size:
                            for key_old in [x for x in keys if new_tail <= x[0] and new_head <= x[1]]:
                                del nxt[key_old]
                                keys.discard(key_old)
                    nxt[key] = premises + (e_k,)
                    by_size.setdefault(size, set()).add(key)
            partial = nxt
            if not partial:
                return set([])

        updated_edges = set([])
        shared = [f"{self.type}:{e_neg}"] + [f"{self.type}:{e_k}" for e_k in base]
        if len(partial) > 1 and len(shared) > 1:
            # one Horn atom for the premises common to all conclusions of the scheme (e_neg and
            # the single-alternative premises), as for D-Prop (sub:propN): recording them with
            # every conclusion would store |conclusions| x |common premises| references. The
            # atom is derived exactly from these premises, so every conclusion keeps the same
            # grounded proofs and proof-tree costs
            self._scheme_atoms = getattr(self, '_scheme_atoms', 0) + 1
            atom = f"{self.type}:scheme{self._scheme_atoms}"
            self.horn_coding.add_inferences(shared, atom)
            shared = [atom]
        for (tail, head), premises in partial.items():
            pre_edges = shared + [f"{self.type}:{e_k}" for e_k in premises]
            new_id = self.add_derived_clause(tail, head, pre_edges)
            if new_id is not None:
                updated_edges.add(new_id)
        return updated_edges

    # bound on the hopeless tests of the pairwise support filter of one apply_role_rule call
    PAIRWISE_SUPPORT_LIMIT = 20000

    def _pairwise_support(self, alternatives, m_tail, m_head, hopeless, hopeless_pairs, budget):
        """Step 2b of apply_role_rule: drop an alternative a of a position k if another position
        j has no alternative b that is compatible with it: b uses a different premise clause and
        M | a | b is not hopeless. Every conclusion using a also uses some b of position j and
        contains M | a | b, so it is rejected (hopeless sets are closed under supersets), or it
        uses one clause at two positions and is subsumed by that clause. Only for at least
        three positions with several alternatives (with two, building the conclusions makes
        the same tests) and within budget[0] hopeless tests (an optimisation only: stopping
        early keeps more alternatives). A pair found hopeless stays hopeless while M grows
        (hopeless_pairs). Returns the number of dropped alternatives, None if a position has
        none left."""
        multi = [k for k, alts in enumerate(alternatives) if len(alts) > 1]
        if len(multi) < 3:
            return 0
        removed = 0
        for k in multi:
            for j in multi:
                if j == k or budget[0] <= 0:
                    continue
                keep = []
                for ia, a in enumerate(alternatives[k]):
                    ok = False
                    for b in alternatives[j]:
                        if b[0] == a[0]:
                            continue
                        key = (k, a[0], j, b[0])
                        if key in hopeless_pairs:
                            continue
                        if budget[0] <= 0:
                            break
                        budget[0] -= 1
                        if hopeless(m_tail | a[1] | b[1], m_head | a[2] | b[2]):
                            hopeless_pairs.add(key)
                            hopeless_pairs.add((j, b[0], k, a[0]))
                            continue
                        ok = True
                        break
                    if ok or budget[0] <= 0:
                        keep.append(a)
                if not keep:
                    return None
                if len(keep) < len(alternatives[k]):
                    removed += len(alternatives[k]) - len(keep)
                    alternatives[k] = keep
        return removed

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

    def isolated_choices(self, conflicts):
        """Op1 for C <= E r.D_1 u ... u E r.D_n, B_i <= A r.F_i, D_i n F_i <= bot,
        with C and B_i conjunctions of concept names. Each definer occurs only in
        its one restriction and its one conflict. Thus no other scheme can use
        these premises or introduce these definers. The full conclusion C n B_1
        n ... n B_n <= bot is n successive conD-Elim steps (record all premises).
        Every proper subset leaves an E r.D_i and is subsumed by the original C
        clause once D-Prop replaces these unconstrained fillers by top. So gm*
        is equivalent, gm was already computed, and dm needs no skipped proof.
        Return the conflicts to skip in the ordinary loop (still deleted by Op1).
        """
        groups = {}
        for c in sorted(conflicts, key=_edge_order):
            ds = self.ftail(c)
            if len(ds) != 2 or any(len(self._forward_star[d]) != 1 or len(self.D2QrD.get(d, ())) != 1
                                  for d in ds):
                continue
            a, x = sorted((next(iter(self.D2QrD[d])) for d in ds), key=lambda n: 'E' in n)
            if 'A' not in a or 'E' not in x or self.get_role(a) != self.get_role(x):
                continue
            if any(len(self._backward_star.get(n, ())) != 1 for n in (a, x)):
                continue
            b, = self._backward_star[a]
            p, = self._backward_star[x]
            if self.fhead(b) == {a} and all(isinstance(n, int) for n in self.ftail(b)):
                groups.setdefault(p, []).append((c, b))

        done = set()
        for p, pairs in groups.items():
            # Each matched existential is unique, so equality covers the whole head.
            if len(pairs) < 2 or len(pairs) != len(self.fhead(p)):
                continue
            if len({self.get_role(n) for n in self.fhead(p)}) != 1:
                continue
            if not all(isinstance(n, int) for n in self.ftail(p)):
                continue
            tail = set(self.ftail(p))
            premises = [f"sub:{p}"]
            for c, b in pairs:
                tail.update(self.ftail(b))
                premises.extend((f"sub:{c}", f"sub:{b}"))
                done.add(c)
            self.add_derived_clause(tail, {-1}, premises)
        return done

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
                    for n in sorted(self.fhead(d), key=_node_key):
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

    def eliminate_roles(self):
        """Role elimination of the main graph (rolE_Sigma, after role isolation): the closure under
        the r-Rule for the roles not in the signature, restricted to the clauses without their
        role literals, computed up to equivalence by Davis-Putnam elimination of these role
        literals instead of by hyper-resolution (r_Res), which can build exponentially many
        intermediate clauses, e.g. A <= E r.X_1 u ... u E r.X_n with B_i <= A r.(not X_i): r_Res
        builds the subsets of the disjuncts, the elimination n resolvents.

        Every forgotten role literal L is read as a propositional variable. Every r-Rule premise
        pattern L_1, ..., L_m of a conflict K = not D_1 u ... u not D_k (role_rule_premise_patterns,
        (a) and (b)) becomes the clause  not L_1 u ... u not L_m  (constraint), derived from K: it
        is a consequence of K (E r.D_1 n A r.D_2 n ... n A r.D_k <= E r.(D_1 n ... n D_k) = bot;
        likewise for (b)), and recorded so in the Horn encoding. Then the role literals are
        eliminated with the A-Rule (eliminate_names: dynamic order, forward and backward
        subsumption, every resolvent recorded with its two premises).

        Equivalence with the r-Rule closure F restricted to the clauses without forgotten
        roles (F0). (1) The patterns are fixed: in the main graph a definer under a forgotten
        role occurs negatively only in the conflicts of D_Sigma(O) (renew_subH drops the clauses
        of cl(O) with such a definer, and the definers of every clause tail have a literal under
        a role of the signature only, Rol_D_parents_all_not_in_Sig), and an r-Rule conclusion
        consists of the residuals C_i of its premises, whose definers are of that kind: no
        conclusion is a conflict with a pattern for a forgotten role. (2) The clauses and the
        constraints entail every r-Rule conclusion (resolve each L_i of a constraint with its
        premise C_i u L_i), hence F0. (3) Conversely, let v satisfy F0 (over the other
        literals); set the role literals true by an inclusion-minimal set S such that v + S
        satisfies F (S = all role literals satisfies it: they occur positively in F). If a
        constraint had all its L_i in S, minimality gives for each i a clause C_i u L_i of F
        whose only true literal is L_i (distinct clauses); the r-Rule conclusion C_1 u ... u C_m
        is in F (or subsumed by a clause of F) and false under v + S: impossible. So v + S
        satisfies the clauses and the constraints. Hence F0 is equivalent to the projection P of
        clauses + constraints onto the other literals. (4) Davis-Putnam elimination (in any
        order, with subsumption, and with the look-ahead doomed, which only skips clauses all of
        whose role-free descendants are redundant) computes P up to equivalence, except that the
        main graph also deletes on the way the clauses with not D of a definer D that no clause
        refers to any more (prune_unreferenced; e.g. A <= E r.X, X <= bot with Sigma = {A}: the
        conflict D_X <= bot of F0 is deleted once E r.D_X is gone). D is never resolved upon and
        never gets a positive occurrence again, so every descendant of a deleted clause contains
        not D, and no kept clause mentions D. So the result R is Sigma-inseparable from F0, not
        equivalent to it: F0 entails R (its clauses are role-free consequences of F, by (3)), and
        a model of R becomes a model of P, hence of F0, by interpreting the deleted definers as
        empty (definers are not in the signature) (audit round 5: the earlier wording claimed
        equivalence). For dm: every result clause has a grounded Horn
        proof by sound inferences (A-Rule steps and the constraints, consequences of their
        conflicts), so the traced axioms entail it. The conflict top <= bot is not a pattern:
        it subsumes every clause (simplify)."""
        roles = self.r_appeared - self.sig_r
        exists_by_role, definer_roles, literals = {}, {}, []
        for n in self.get_node_set():
            if isinstance(n, frozenset):
                D, r = self.get_role_and_definer(n)
                if r not in roles:
                    continue
                literals.append(n)
                definer_roles.setdefault(D, set()).add(r)
                if 'E' in n:
                    exists_by_role.setdefault(r, []).append(n)
        for r in exists_by_role:
            exists_by_role[r].sort(key=_node_key)
        self._exists_by_role = exists_by_role
        try:
            conflicts = [e for e in self._backward_star.get(-1, ()) if self.is_definer_clause(e)]
            self._role_vars = set(literals)
            for c in sorted(conflicts, key=_edge_order):
                tail = sorted(self.ftail(c))
                for r in sorted(set.intersection(*(definer_roles.get(D, set()) for D in tail))):
                    for pattern in self.role_rule_premise_patterns(tail, r):
                        self.add_derived_clause(set(pattern), {-1}, [f"{self.type}:{c}"])
            self._exists_by_role = None
            self.eliminate_names(literals)
        finally:
            self._exists_by_role = None
            self._role_vars = None

    def fixed_role_patterns(self):
        """In pre[r] after concept elimination, try ordered elimination for a disjunction
        of role literals. If no definer under a remaining role occurs negatively outside
        pure conflicts, no r-Rule conclusion can supply a new pattern: its tail is a union
        of tails of role premises. Thus the fixed-pattern proof of eliminate_roles applies.
        No unreferenced definers are pruned here. The projection consists solely of negative
        definer clauses, so every entailed conflict has a subsumer in it (set just its
        definers true). As in r_Res, unusable tails cannot contribute to an exportable
        conflict: resolution on role literals never removes a negative definer. Every
        constraint and resolvent has the same sound Horn justification as in the main graph.
        """
        if not any(len(self.fhead(e)) > 1 for e in self._hyperedge_attributes):
            return False
        fillers = {self.get_concept(n) for n, star in self._backward_star.items()
                   if star and isinstance(n, frozenset)}
        return all(self.fhead(e) == {-1} or fillers.isdisjoint(self.ftail(e))
                   for e in self._hyperedge_attributes)

    def resolution(self, new_edges):
        """Saturation used to compute D_Sigma(O) (paper, Lemma 1): all concept names are
        eliminated with the A-rule (Davis-Putnam style: all resolvents on A are added, then the
        clauses with A are removed; singleton conflicts are propagated on the way, see
        propagate_singleton_conflicts), then r-Rule saturation (or its projection onto
        conflicts when fixed_role_patterns applies).
        Afterwards every conflict not D_1 u ... u not D_n entailed by the clauses that get_result
        can export for the role r of the graph (Def. 4 (i)) is subsumed by a conflict of the
        hypergraph (also exportable: a non-empty subset of an exportable set is exportable), or
        the hypergraph contains top <= bot. Only those conflicts (and those their derivations
        need) are complete: the pruning of unusable and useless definer sets (unusable_definers)
        does not derive conflicts that can neither be exported nor consumed by an r-Rule step
        with a usable conclusion, e.g. D_1 n D_2 <= bot for two existential-only definers
        E r.D_1, E r.D_2 with disjoint fillers (entailed, but the two r-successors may differ).
        Without the pruning (definer_literals None) every entailed conflict is subsumed (audit
        round 5: the earlier wording claimed this for every conflict).

        A role-isolation graph pre[r] stops as soon as it has top <= bot (Contradiction): then
        the clauses, hence O, are inconsistent, and get_result exports the empty conflict
        (top <= bot), which subsumes every other conflict (an empty set of definers satisfies
        Def. 4 (i) trivially). Before (audit round 4), top <= bot was not exported; a conflict
        of another role subsumed by a stronger one (e.g. a singleton) whose consequence was
        top <= bot then left neither its own consequences nor top <= bot, so the inconsistency
        of O could be lost. Without top <= bot every subsumer is non-empty, and a non-empty
        subset of a conflict accepted for r is accepted for r too."""
        try:
            if self.has_hyperedge({0}, {-1}):
                return
            self.eliminate_names([n for n in self.get_node_set() if isinstance(n, int) and n > 0])

            self.deleteRedundantEdges()

            if self.has_node(-1):
                if self.type != 'sub' and self.fixed_role_patterns():
                    self.eliminate_roles()
                    self.deleteRedundantEdges()
                else:
                    self.r_Res()
        except Contradiction:
            pass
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

    def clause_literal_exprs(self, e_id):
        """(definers of the tail, expression ids of the other literals) of the clause e_id: the
        clause reads  not D_1 u ... u not D_n u C_1 u ... u C_k. Head literals are concept names
        and concepts built by conD-Elim / D-Prop (no role literal Q r.D); top in the tail and
        bottom in the head are neutral."""
        E = self.D2CD.exprs
        definers, literals = set(), []
        # (nodes in a run-independent order: new expressions get their ids in this order)
        for n in sorted(self.get_hyperedge_tail(e_id), key=_node_key):
            if isinstance(n, str):
                assert n[0] == 'D'
                definers.add(n)
            elif n != 0:
                literals.append(E.neg(self.node_expr(n)))
        for n in sorted(self.get_hyperedge_head(e_id), key=_node_key):
            if n != -1:
                assert isinstance(n, (int, str)) and not self.is_definer(n)
                literals.append(self.node_expr(n))
        return definers, literals

    def get_conjunct_tail_for_one_D(self, D):
        """C_2 n ... n C_n for the clauses  not D u C_j  of D, as a graph node (concept_node; a
        token of an expression id, owl:Thing if D has no clause), with the Horn atoms of these
        clauses. (False, definers) if a clause of D has a role literal Q r.D' (D' is processed
        first), (None, None) if a clause has a further negative definer."""
        if not self.has_node(D):
            return "owl:Thing", []

        edgesWithNegD = self.get_forward_star(D)
        if not edgesWithNegD:
            return "owl:Thing", []

        set_counjunct = []
        list_edges = []
        # in creation order: the first clause with a role literal or a further definer decides
        # the answer (run-independent)
        for e_id in sorted(edgesWithNegD, key=_edge_order):
            tail_e =self.get_hyperedge_tail(e_id)
            log(self.get_hyperedge_attributes(e_id))
            assert tail_e == {0} or 0 not in tail_e
            head_e = self.get_hyperedge_head(e_id)
            definersInHead = {self.get_role_and_definer(n)[0] for n in head_e if isinstance(n, frozenset)}
            if definersInHead:
                # we do not propogate on edges with literal QrD
                # it is saved for next iteration
                return False, definersInHead

            e_setD, e_disjuncts = self.clause_literal_exprs(e_id)
            if len(e_setD) == 1:
                set_counjunct.append(e_disjuncts)
                list_edges.append(f"{self.type}:{e_id}")
            else:
                log(self.get_hyperedge_attributes(e_id))
                return None, None

        assert set_counjunct
        # C_2 n ... n C_n, factored as for C_D (LazyCD): a restriction shared by several C_j is
        # written once. It stays an expression of the shared table (never rendered here): a
        # propagated filler can be exponentially larger as a string than as a DAG
        E = self.D2CD.exprs
        return self.concept_node(E.factor(set_counjunct)), list_edges

    def role_literals_by_definer(self):
        """definer D -> the role literals Q r.D (r in the signature) that are nodes of the graph.
        D-Prop creates no role literal (it replaces them by concept tokens), so an index built
        before it stays a superset of the literals present (D_prop_one_D checks has_node)."""
        index = {}
        for n in self.get_node_set():
            if isinstance(n, frozenset):
                D, r = self.get_role_and_definer(n)
                if r in self.sig_r:
                    index.setdefault(D, []).append(n)
        return index

    def D_prop_one_D(self, D, conjunct_tail, edgesGenerateConjunctTail, literals=None):
        # conjunct_tail (graph node of get_conjunct_tail_for_one_D): conjunction of all C of the
        # form:  \neg D  \sqcup C
        # literals: the role literals Q r.D (r in the signature) that may be nodes of the graph
        # (role_literals_by_definer); default: all of them, by scanning the signature roles
        if literals is None:
            literals = [frozenset([q, r, D]) for r in self.sig_r for q in ('E', 'A')]
        literals = sorted((n for n in literals if self.has_node(n)), key=_node_key)
        E = self.D2CD.exprs
        filler = self.node_expr(conjunct_tail)
        # one Horn atom for the clauses of D (shared by all parents: recording them for every
        # parent would store |parents| x |clauses| premise references)
        if edgesGenerateConjunctTail:
            self._prop_atoms = getattr(self, '_prop_atoms', 0) + 1
            atom = f"{self.type}:prop{self._prop_atoms}"
            self.horn_coding.add_inferences(edgesGenerateConjunctTail, atom)
            edgesGenerateConjunctTail = [atom]

        # first delete all tautology coursed by replacing D to \top in Ar.D
        if not self.has_node(D):
            for ArD in [n for n in literals if 'A' in n]:
                # replacing D to \top in Ar.D create tautology, which can be deleted directly
                self.remove_node(ArD)
            literals = [n for n in literals if 'E' in n]

        for QrD in literals:
            # obtain all edges with node Qr.D
            edgesQrD = set([])
            if self.has_node(QrD):
                edgesQrD.update(self.get_backward_star(QrD))

            log('edges:', edgesQrD)

            # replace all positive D to conjunct_tail)
            # in creation order: of equal new clauses the first derivation is recorded
            # (add_hyperedges_with_horn_encoding), run-independently
            for e_id in sorted(edgesQrD, key=_edge_order):
                tail = self.get_hyperedge_tail(e_id)
                head = self.get_hyperedge_head(e_id)

                # a set: distinct definers can propagate to the same restriction
                new_head = set()
                for n in head:
                    if isinstance(n, frozenset) and D in n:
                        r = self.get_role(n)
                        if 'E' in n:
                            new_n = self.concept_node(E.quant('some', self.role_name(r), filler))
                        else:
                            assert 'A' in n
                            if filler == E.TOP:
                                new_n = 'owl:Thing'
                            else:
                                new_n = self.concept_node(E.quant('all', self.role_name(r), filler))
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
        literals = self.role_literals_by_definer()
        while definerCandidates:
            definerUpdate = set([])

            # by name (run-independent): the order decides which of equal propagated clauses
            # is created first and recorded in the Horn encoding (audit round 8)
            for D in sorted(definerCandidates):
                D_conjunct_tail, list_edges = self.get_conjunct_tail_for_one_D(D)
                log("definer propogation:", D, D_conjunct_tail, list_edges)
                if D_conjunct_tail:
                    self.D_prop_one_D(D, D_conjunct_tail, list_edges, literals.get(D, ()))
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
