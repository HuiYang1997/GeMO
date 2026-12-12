import os, pickle
from .tools import log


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

    def _resolve_all(self, root):
        """For every atom reachable from root, a set of answer literals from which it was
        derived. Atoms are first resolved in the order in which they were recorded (every
        premise of a first-recorded inference was recorded before), which gives every atom a
        derivation without recursion; further passes then replace a derivation by a smaller
        one where another recorded inference allows it. Each assigned set derives its atom,
        so every result is sound."""
        reachable, stack = set([root]), [root]
        while stack:
            atom = stack.pop()
            for pre in self.clauses.get(atom, ()):
                for n in pre:
                    if n not in reachable and n in self.clauses and n not in self.answer_literals:
                        reachable.add(n)
                        stack.append(n)

        order = [a for a in self.clauses if a in reachable]
        result = {}

        def candidate(pre):
            s = set([])
            for n in pre:
                if n in self.answer_literals:
                    s.add(n)
                elif n in result:
                    s |= result[n]
                else:
                    return None
            return s

        for _ in range(10):
            changed = False
            for atom in order:
                best = result.get(atom)
                for pre in self.clauses[atom]:
                    c = candidate(pre)
                    if c is not None and (best is None or len(c) < len(best)):
                        best = c
                if best is not None and (atom not in result or len(best) < len(result[atom])):
                    result[atom] = best
                    changed = True
            if not changed:
                break
        return result

    def search(self, node, history=None):
        # a smallest found set of answer literals from which node was derived
        assert node in self.clauses
        if node not in self.history_result:
            self.history_result.update(self._resolve_all(node))
        return self.history_result.get(node, set([]))

    def search_all(self, node, history=None):
        # union, over all recorded inferences of node, of the derivations of their premises
        assert node in self.clauses
        if node in self.history_result_all:
            return self.history_result_all[node]
        resolved = self._resolve_all(node)
        result_candidates = set([])
        for pre in self.clauses[node]:
            s = set([])
            for n in pre:
                if n in self.answer_literals:
                    s.add(n)
                elif n in resolved:
                    s |= resolved[n]
                else:
                    break
            else:
                result_candidates |= s
        if result_candidates:
            self.history_result_all[node] = result_candidates
        return result_candidates
