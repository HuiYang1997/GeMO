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
    '''
    :param dic: input dictionary
    :param type: if type is true, we do not include the initial edges in the graph
    :param out: if out is true, then we the set of nodes A is connected to is collect in a list
    :return: unfolded dictionary
    '''
    result_dic = {}
    current_key = set([])
    calculated_key = set([])
    flag_loop = False

    def unfold_A(k):
        nonlocal result_dic, current_key, flag_loop, calculated_key, dic
        if k in result_dic:
            return set(result_dic[k])
        else:
            current_key.add(k)
            calculated_key.add(k)
            if type:
                result = set([])
            else:
                result = set(dic[k])
            for n in dic[k]:
                if n == k:
                    continue
                # print(n)
                if n in current_key:
                    flag_loop = True
                    # print(current_key)
                    continue
                if n in calculated_key:
                    if n in result_dic:
                        result.update(result_dic[n])
                    continue
                elif n not in dic:
                    result.add(n)
                else:
                    result.update(unfold_A(n))
            current_key.remove(k)
            if not current_key:
                flag_loop = False
                calculated_key = set([])
            if not flag_loop:
                if out:
                    result_dic[k] = list(result)
                else:
                    result_dic[k] = result
            # return list(result)
            return result

    for k in dic:
        assert current_key == set([])
        assert calculated_key == set([])
        assert flag_loop == False
        unfold_A(k)
    return result_dic


import logging

LOGGER = logging.getLogger("gemo")


def log(*args):
    # debug trace of the algorithm (the original prototype printed all of this to stdout)
    if LOGGER.isEnabledFor(logging.DEBUG):
        LOGGER.debug(" ".join(str(a) for a in args))
