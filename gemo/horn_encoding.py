import heapq
import os, pickle
from .tools import log


def _atom_key(atom):
    # run-independent sort key of a Horn atom: a string (edge or scheme atom), or a frozenset of
    # definers (a conflict of D_Sigma(O), see resolution.get_result)
    if isinstance(atom, frozenset):
        return (1, tuple(sorted(atom)))
    return (0, (atom,))


def _premise_key(pre):
    return sorted(map(_atom_key, pre))


class horn_encoding(object):
    def __init__(self, clauses=None, answer_literals=None, root='0'):
        if clauses is None:
            clauses = {}
        if answer_literals is None:
            answer_literals = set([])

        self.clauses = clauses
        self.answer_literals = answer_literals

        self.history_result = {}
        self.history_result_all = {}

    def save(self, dir):
        clausePath = os.path.join(dir, "clauses.txt")
        with open(clausePath, 'wb') as fClause:
            pickle.dump(self.clauses, fClause)

        answerLiterals = os.path.join(dir, "answerLiterals.txt")
        with open(answerLiterals, 'wb') as fAnswerLiterals:
            pickle.dump(self.answer_literals, fAnswerLiterals)

        return

    def load(self, dir):
        clausePath = os.path.join(dir, "clauses.txt")
        with open(clausePath, 'rb') as fClause:
            self.clauses = pickle.load(fClause)

        answerLiterals = os.path.join(dir, "answerLiterals.txt")
        with open(answerLiterals, 'rb') as fAnswerLiterals:
            self.answer_literals = pickle.load(fAnswerLiterals)
        return

    def clean(self):
        self.history_result = {}
        self.history_result_all = {}

    def add_inferences(self, pre, con):

        pre_frozen = frozenset(pre)
        for item in pre:
            assert item in self.clauses or item in self.answer_literals

        if con in self.clauses:
            self.clauses[con].add(pre_frozen)
        else:
            self.clauses[con] = {pre_frozen}
        return

    def add_iniitial(self, edge_id):
        # we assume the edge is a tuple (tail, head)
        self.answer_literals.add(edge_id)
        return

    def _justify(self, root):
        """One grounded justification (a recorded premise set) for every atom from which root
        depends and that is derivable from the answer literals, chosen by a Knuth-style
        generalisation of Dijkstra's algorithm: an atom is justified by the inference of
        smallest cost, where an answer literal costs 1 and an inference the sum of the costs of
        its premises (the size of the proof tree, an upper bound of its number of answer
        literals). Atoms are justified in order of cost and every premise of a chosen inference
        is justified before its conclusion, so the justifications form an acyclic, grounded
        proof DAG. O(E log E) heap operations and additions, and O(E) stored references and
        costs, for E recorded premise references; no support set is materialised (they are
        collected once, by _leaves). Costs are exact Python integers: a tree cost can grow
        exponentially with the depth of a shared proof DAG, and binary64 floats would make
        distinct costs above 2^53 equal (or infinite), so the cheaper of two proofs could lose
        the tie-break (audit round 5). These bounds count an integer operation and a stored
        cost as one unit: a cost has O(d log E) bits for a proof DAG of depth d (it is at most
        E^d), so in bit operations the time is O(E log E * d log E) and the memory
        O(E * d log E) bits, e.g. quadratic for a chain of E doubling inferences (audit
        round 6). Costs stay small (one machine word) unless proof trees are exponentially
        larger than their DAGs."""
        reachable, stack = set([root]), [root]
        while stack:
            atom = stack.pop()
            for pre in self.clauses.get(atom, ()):
                for n in pre:
                    if n not in reachable and n in self.clauses and n not in self.answer_literals:
                        reachable.add(n)
                        stack.append(n)

        literals = self.answer_literals
        waiting = {}    # atom -> inferences (indices into infs) with this unjustified premise
        infs = []       # (conclusion, premises)
        unjustified = []  # number of distinct derived premises of infs[i] not yet justified
        heap = []
        for con in self.clauses:
            if con not in reachable:
                continue
            # premise sets in a fixed order: the index of an inference breaks ties between
            # proofs of equal cost, and the iteration order of a set of strings changes from
            # run to run (hash randomisation), which made dm differ between runs (audit round 7)
            for pre in sorted(self.clauses[con], key=_premise_key):
                need = {n for n in pre if n not in literals}
                if not need <= reachable:  # a premise that is never derived
                    continue
                i = len(infs)
                infs.append((con, pre))
                unjustified.append(len(need))
                for n in need:
                    waiting.setdefault(n, []).append(i)
                if not need:
                    heapq.heappush(heap, (len(pre), i))

        just, cost = {}, {}
        while heap:
            c, i = heapq.heappop(heap)
            con, pre = infs[i]
            if con in just:
                continue
            just[con], cost[con] = pre, c
            for j in waiting.pop(con, ()):
                unjustified[j] -= 1
                if unjustified[j] == 0:
                    con2, pre2 = infs[j]
                    if con2 not in just:
                        heapq.heappush(heap, (sum(1 if n in literals else cost[n] for n in pre2), j))
        return just

    def _leaves(self, premise_sets, just):
        """The answer literals of the proof DAG of just below the given premise sets."""
        result, seen = set([]), set([])
        stack = [n for pre in premise_sets for n in pre]
        while stack:
            n = stack.pop()
            if n in seen:
                continue
            seen.add(n)
            if n in self.answer_literals:
                result.add(n)
            else:
                stack.extend(just[n])
        return result

    def _grounded(self, node, just):
        """The recorded inferences of node all of whose premises are derivable."""
        return [pre for pre in self.clauses[node]
                if all(n in self.answer_literals or n in just for n in pre)]

    def search(self, node, history=None):
        # a small set of answer literals from which node was derived (one proof)
        assert node in self.clauses
        if node not in self.history_result:
            just = self._justify(node)
            self.history_result[node] = self._leaves([just[node]], just) if node in just else set([])
        return self.history_result[node]

    def search_all(self, node, history=None):
        # union, over all recorded inferences of node with derivable premises, of the answer
        # literals of one proof of each premise
        assert node in self.clauses
        if node in self.history_result_all:
            return self.history_result_all[node]
        just = self._justify(node)
        result_candidates = self._leaves(self._grounded(node, just), just)
        if result_candidates:
            self.history_result_all[node] = result_candidates
        return result_candidates
