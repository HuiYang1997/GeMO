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
        log(pre, con)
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

    def search(self, node, history=None):
        if history is None:
            history = set([])

        assert node in self.clauses
        if node in self.history_result:
            return self.history_result[node]

        new_history = history | {node}

        result_candidates, l_candidate = set([]), 0
        premises_filtered = set([frozenset(s) for s in self.clauses[node]])
        for pre_list in premises_filtered:
            result_current = set([])
            for n in pre_list:
                if n in self.answer_literals:
                    result_current.add(n)
                else:
                    if n not in new_history:
                        new_result = self.search(n, new_history)
                        # result_current.update(new_result)
                        if new_result:
                            result_current.update(new_result)
                        else:
                            break
                    else:
                        break
            else:
                if l_candidate == 0 or len(result_current) < l_candidate:
                    result_candidates, l_candidate = result_current, len(result_current)

        if result_candidates:
            self.history_result[node] = result_candidates

        return result_candidates

    def search_all(self, node, history=None):
        if history is None:
            history = set([])

        assert node in self.clauses
        if node in self.history_result_all:
            return self.history_result_all[node]

        new_history = history | {node}

        result_candidates = set([])
        premises_filtered = set([frozenset(s) for s in self.clauses[node]])
        for pre_list in premises_filtered:
            result_current = set([])
            for n in pre_list:
                if n in self.answer_literals:
                    result_current.add(n)
                else:
                    if n not in new_history:
                        new_result = self.search(n, new_history)
                        # result_current.update(new_result)
                        if new_result:
                            result_current.update(new_result)
                        else:
                            break
                    else:
                        break
            else:
                result_candidates.update(result_current)

        if result_candidates:
            self.history_result_all[node] = result_candidates

        return result_candidates
