import os


def mkdir(path):
    folder = os.path.exists(path)
    if not folder:
        os.makedirs(path)


def trans_back(axioms):
    return axioms.replace('(implies ', 'SubClassOf(').replace('(equivalent ', 'EquivalentClasses(') \
        .replace('(some ', 'ObjectSomeValuesFrom(').replace('(and ', 'ObjectIntersectionOf(') \
        .replace('(all ', 'ObjectAllValuesFrom(').replace('(or ', "ObjectUnionOf(") \
        .replace("(not ", "ObjectComplementOf(")


def unfold(dic, type=None, out=None):
    """Transitive closure of the relation dic (key -> iterable of successors): result[k] = all
    nodes reachable from k (type: without the direct successors' own entry, i.e. only nodes
    reached through keys of dic). Iterative (no recursion limit); a key on a cycle gets the
    nodes reachable from it."""
    result_dic = {}
    for root in dic:
        if root in result_dic:
            continue
        # iterative DFS computing the closure of each key after its successors (post-order)
        stack, on_stack = [(root, iter(list(dic[root])))], {root}
        while stack:
            k, it = stack[-1]
            n = next(it, None)
            if n is not None:
                if n != k and n in dic and n not in result_dic and n not in on_stack:
                    on_stack.add(n)
                    stack.append((n, iter(list(dic[n]))))
                continue
            stack.pop()
            on_stack.discard(k)
            result = set() if type else set(dic[k])
            for n in dic[k]:
                if n == k:
                    continue
                if n in result_dic:
                    result.update(result_dic[n])
                elif n not in dic:
                    result.add(n)
            result_dic[k] = list(result) if out else result
    return result_dic


import logging

LOGGER = logging.getLogger("gemo")


def log(*args):
    # debug trace of the algorithm (the original prototype printed all of this to stdout)
    if LOGGER.isEnabledFor(logging.DEBUG):
        LOGGER.debug(" ".join(str(a) for a in args))
