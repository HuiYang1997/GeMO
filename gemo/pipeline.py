import re
import copy

from .resolution_over_hypergraph import resolution
from queue import Queue
from .resolution import subH, _node_key
from func_timeout import FunctionTimedOut
from .horn_encoding import horn_encoding
from .tools import log
from .hypergraph_ont import OWL_THING, OWL_NOTHING, minimal_sets, _edge_order
import os
import re
import time


class traversalH(resolution):
    def __init__(self, file):
        super().__init__(file)
        self.ontpath = file
        self.original_edges = frozenset(self.get_hyperedge_id_set())

        self.signature_r = None
        self.signature_c = None

        self.new_e_id_sig = set([])
        self.updated_flag = False

        self.too_many_edges = False
        self.r2non_sig_r = {}

        self.horn_encoding = horn_encoding()
        # trace the deductive module back to the clauses of cl(O) in main() (if False, main()
        # returns an empty "deductive_module_clauses")
        self.trace_deductive_module = True
        self._excluded_definers = {}

    def compute_Sr(self, edgesInStarModule, rolesInStarModule):
        # add original axioms as answer literals
        if not edgesInStarModule:
            return True
        assert frozenset(self.get_hyperedge_id_set()) == self.original_edges
        for e_id in edgesInStarModule:
            self.horn_encoding.add_iniitial(e_id)

        assert self.horn_encoding.answer_literals

        # preprocessing: compute all set D whose conjunction are empty
        log("Computing S^r...")
        for r in sorted(rolesInStarModule):
            try:
                # pre[r] records its inferences in self.horn_encoding itself (no copies)
                self.extract_Dr(r, self.horn_encoding, edgesInStarModule)
            except FunctionTimedOut:
                # todo: timeout
                return False
            if frozenset() in self.result_conjunctD:
                # top <= bot: O is inconsistent, and the empty conflict subsumes every other
                # one (delete_redundant_conjunct keeps it alone)
                break

        for e_id in edgesInStarModule:
            assert e_id in self.horn_encoding.answer_literals

        self.delete_redundant_conjunct()
        log('resulted numer of conjunction:', len(self.result_conjunctD))
        return True

    def subsumption_minimal(self, edges):
        """The clauses of edges not subsumed by another one of them (audit round 5): everything
        below (role isolation, cl_Sigma(O), the main graph and the Horn answer literals) uses only
        these. E.g. A <= bot subsumes A <= E r.W, which would otherwise make r a role with an
        existential literal in cl_Sigma(O), whose role isolation can be exponential although its
        conflicts are all redundant.

        Exact: the kept clauses are equivalent to all of them. They keep the normal form that
        the computation relies on (definers occur positively only in role literals Q r.D, at
        most one literal per definer, acyclic parents): a subset can only lose occurrences; a
        definer whose literal is lost occurs only negatively, can be read as empty, and its
        clauses are deleted (delete_unreferenced_definers) or ignored (it has no literal in
        cl_Sigma(O)). The selection of cl_Sigma(O) is not disturbed: a subsumer of a clause of
        cl_Sigma(O) is in cl_Sigma(O) (its negative definers are among those of the clause).
        dm only gets fewer clauses to trace."""
        signed = {}
        for e in edges:
            # (literals as comparable keys: minimal_sets orders them)
            signed[e] = frozenset([(0, _node_key(n)) for n in self.get_hyperedge_tail(e) if n != 0]
                                  + [(1, _node_key(n)) for n in self.get_hyperedge_head(e) if n != -1])
        keep = minimal_sets(signed, _edge_order)
        if len(keep) < len(signed):
            log("subsumed clauses of the star module:", len(signed) - len(keep))
        return set(keep)

    def clear(self):
        # Rol_D_parents_all_not_in_Sig, for the current signature
        self._excluded_definers = {}
        self.too_many_edges = False
        self.r2non_sig_r = {}

        for e_id in self.new_e_id_sig:
            self.remove_hyperedge(e_id)
        self.new_e_id_sig = set([])

        self.horn_encoding = horn_encoding()
        self.result_conjunctD = set([])

        # self.horn_encoding = horn_encoding()

    def e_has_non_sig_r(self, e, type='H'):
        if type == 'H':
            for n in self.get_hyperedge_head(e):
                if isinstance(n, frozenset):
                    if self.get_role(n) not in self.signature_r:
                        return True
        else:
            for n in self.sub_H.get_hyperedge_head(e):
                if isinstance(n, frozenset):
                    if self.sub_H.get_role(n) not in self.signature_r:
                        log(self.sub_H.get_role(n))
                        return True

        return False

    def Rol_D_all_not_in_Sig(self, D):
        # return True if Rol(D) all not in Signature or non-forgettable r
        # (i,e, Rol(D) in the complement of union of Signature and non-forgettable r),
        #
        # False Otherwise
        assert D[0] == 'D'
        for QrD in self.D2QrD.get(D, ()):
            r = self.get_role(QrD)
            if r in self.signature_r or r in self.non_forgetable_r:
                return False
        return True

    def Rol_D_parents_all_not_in_Sig(self, D):
        # return True if (i) D is a definer;
        #             and (ii) D or a definer D1 with D \prec D1 (an ancestor) has Rol(D1) all
        #                  not in the signature.
        # False Otherwise.
        # The flag is propagated from the parents (D_order: direct parents) and memoised per
        # signature (reset by clear()), instead of materialising the ancestor relation.
        if not (isinstance(D, str) and D[:1] == 'D'):
            return False
        memo = self._excluded_definers
        if D in memo:
            return memo[D]
        # iterative post-order over the (acyclic) parent relation
        stack = [D]
        while stack:
            d = stack[-1]
            if d in memo:
                stack.pop()
                continue
            pending = [p for p in self.D_order.get(d, ()) if p not in memo]
            if pending and not self.Rol_D_all_not_in_Sig(d):
                stack.extend(pending)
                continue
            stack.pop()
            memo[d] = self.Rol_D_all_not_in_Sig(d) or any(memo[p] for p in self.D_order.get(d, ()))
        return memo[D]

    def renew_subH(self, Pe):
        self.sub_H = subH(self.horn_encoding)

        # initialize signature
        self.sub_H.sig_r = self.signature_r
        self.sub_H.sig_c = self.signature_c
        self.sub_H.id2concept = self.id2concept
        self.sub_H.id2role = self.id2role
        self.sub_H.D2CD = copy.deepcopy(self.D2CD)

        # After role isolation, identify existential definers of retained roles with
        # equal C_D. Otherwise resolving a conflict of n fillers each used under two
        # roles can produce 2^n copies. Select cl_Sigma on the original occurrences
        # first. The added conflicts only mention definers of forgotten roles.
        #
        # A model of the renamed graph satisfies the original graph when each copy
        # is interpreted as its representative (Sigma unchanged). Conversely
        # the substitution D := C_D makes each renamed premise identical to its original,
        # so O entails gm and gm*, and the traced dm entails gm*. For a shared D,
        # conD-Elim tests each role and D-Prop replaces all its existential literals.
        first, rename = {}, {}
        for node in sorted(self.cl_sigma_role_literals, key=_node_key):
            D, r = self.get_role_and_definer(node)
            if 'E' in node and r in self.signature_r:
                rep = first.setdefault(self.D2CD.expr[D], D)
                if rep != D:
                    rename[D] = rep
                    rename[node] = frozenset(('E', r, rep))

        # copy hyperedges, in creation order (run-independent: it fixes the ids of the copies)
        for e in sorted(Pe, key=_edge_order):
            e_tail, e_head = self.get_hyperedge_tail(e), self.get_hyperedge_head(e)
            # ignore all edges that contain literals of the form "\neg D" such that
            #           there exists D1 such that D \prec D1, Rol(D1) all not in Signature
            if not {n for n in e_tail if self.Rol_D_parents_all_not_in_Sig(n)}:
                if rename:
                    e_tail = {rename.get(n, n) for n in e_tail}
                    e_head = {rename.get(n, n) for n in e_head}
                self.sub_H.add_hyperedge(e_tail, e_head)
                self.sub_H.r_appeared.update({self.get_role(n) for n in e_head if self.get_role(n)})

                # record the inference
                new_id = self.sub_H.get_hyperedge_id(e_tail, e_head)
                log(e_tail, e_head)
                self.sub_H.horn_coding.add_inferences([e], f"sub:{new_id}")
        return

    def step_A_Res(self):
        log(self.signature_c)
        currentEdges = frozenset(self.sub_H.get_hyperedge_id_set())
        try:
            self.sub_H.forget_new(currentEdges, self.signature_c)
        except FunctionTimedOut:
            log('time out in A-Res')
            return False
            # return -1, 0, l_star, l_conjunct, l_traversal_1, 0, average_size_axiom_star
        return True

    def step_r_Res(self, set_conjunctD):
        """rolE_Sigma(RI_Sigma(O)): add the clauses  not D_1 u ... u not D_n  of D_Sigma(O),
        eliminate the roles outside the signature (the r-Rule closure without their literals,
        computed by subH.eliminate_roles), then delete the clauses that still contain such
        roles (none) and the added conflicts of excluded definers."""
        new_edges_id = set([])
        # (in a run-independent order: it fixes the ids of the new clauses)
        for conjunctD in sorted(set_conjunctD, key=lambda s: (len(s), sorted(s))):
            # the empty conflict (top <= bot, a role isolation graph is inconsistent) is the
            # clause top <= bot; its Horn atom is frozenset() (get_result)
            tail = set(conjunctD) or {0}
            if not self.sub_H.has_hyperedge(tail, {-1}):
                self.sub_H.add_hyperedge(tail, {-1})
                new_id = self.sub_H.get_hyperedge_id(tail, {-1})

                # horn-encoding
                self.sub_H.horn_coding.add_inferences([frozenset(conjunctD)], f"sub:{new_id}")
                new_edges_id.add(new_id)
        log("subH r_appear:", len(self.sub_H.r_appeared))
        log("subH edges:", len(self.sub_H.get_hyperedge_id_set()))

        # Index the actual literals after renaming (prune_unreferenced needs all of them).
        for n in self.sub_H.get_node_set():
            if isinstance(n, frozenset):
                self.sub_H.D2QrD.setdefault(self.get_concept(n), set()).add(n)
        try:
            if frozenset() not in set_conjunctD:
                # (with top <= bot, simplify deletes every other clause)
                self.sub_H.eliminate_roles()
        except FunctionTimedOut:
            log('time out in r_Res')
            return False

        # delete the clauses with a role not in the signature, and the added clauses of
        # D_Sigma(O) whose definers are excluded from cl_Sigma(O) (as in renew_subH)
        edges_to_delete = {e for e in self.sub_H.get_hyperedge_id_set()
                           if self.e_has_non_sig_r(e, 'subH')
                           or (e in new_edges_id and any(self.Rol_D_parents_all_not_in_Sig(n)
                                                         for n in self.sub_H.get_hyperedge_tail(e)))}
        for e_id in edges_to_delete:
            self.sub_H.remove_hyperedge(e_id)

        return self.sub_H.get_hyperedge_id_set()

    def definers_in_edges(self):
        """The definers occurring in the clauses of sub_H (as not D or in Q r.D); HALP keeps
        isolated nodes, so the node set may contain definers that no clause mentions."""
        H = self.sub_H
        found = set()
        for e in H.get_hyperedge_id_set():
            found.update(n for n in H.get_hyperedge_tail(e) if H.is_definer(n))
            found.update(H.get_role_and_definer(n)[0] for n in H.get_hyperedge_head(e) if isinstance(n, frozenset))
        return found

    def simplify(self):
        """Delete subsumed clauses (Theorem 4), then the clauses with a definer that no
        remaining clause refers to (Definition 6, step 2). Returns True if a clause was
        deleted."""
        before = len(self.sub_H.get_hyperedge_id_set())
        self.sub_H.deleteRedundantEdges()
        self.delete_unreferenced_definers()
        return len(self.sub_H.get_hyperedge_id_set()) != before

    def delete_unreferenced_definers(self):
        """Definition 6, step 2, for definers, generalised to definers that are not reachable:
        a clause is kept iff all its negative definers are reachable, where the definers of the
        role literals Q r.D of the kept clauses are reachable (least fixpoint, starting from the
        clauses without negative definer). This deletes the clauses of a definer that no clause
        refers to (e.g. because role elimination deleted its literals), then those of the
        definers referred to only by such clauses, and also whole cycles of definers referred
        to only from within (e.g. D <= E r.D once the clause with E r.D outside is subsumed).

        Sigma-inseparable (modulo the definers): the kept clauses are a subset, and a model of
        them becomes a model of all clauses by interpreting every unreachable definer as empty:
        each deleted clause contains not D for an unreachable D, and no kept clause contains an
        unreachable definer (its negative definers are reachable, and the definers of its role
        literals become reachable). Definers are not in the signature, and gm (definers replaced
        by C_D) follows from the kept clauses by the same substitution argument as before.
        Returns True if a clause was deleted."""
        H = self.sub_H
        reachable, need, waiting, queue = set(), {}, {}, []
        for e in H.get_hyperedge_id_set():
            ds = {n for n in H.get_hyperedge_tail(e) if H.is_definer(n)}
            if ds:
                need[e] = len(ds)
                for d in ds:
                    waiting.setdefault(d, []).append(e)
            else:
                queue.append(e)
        while queue:
            e = queue.pop()
            for n in H.get_hyperedge_head(e):
                if isinstance(n, frozenset):
                    D = H.get_role_and_definer(n)[0]
                    if D not in reachable:
                        reachable.add(D)
                        for c in waiting.pop(D, ()):
                            need[c] -= 1
                            if need[c] == 0:
                                queue.append(c)
        delete = [e for e, k in need.items() if k > 0]
        for e in delete:
            H.remove_hyperedge(e)
        return bool(delete)

    def mapback2sub_ont(self):
        # the goal: exactly the clauses whose axioms are written to gm* (output_edges: one
        # representative per written axiom, no tautologies), so that dm traces only what gm*
        # needs; the other clauses stay available as intermediate steps of their proofs
        con = 'Final'
        pre_edges = [f"sub:{e}" for e in self.sub_H.output_edges()]

        self.sub_H.horn_coding.add_inferences(pre_edges, con)

        self.sub_H.horn_coding.clean()
        # l_greedy = len(self.sub_H.horn_coding.search(con))
        Pe_deductM = self.sub_H.horn_coding.search_all(con)

        return Pe_deductM

    def D_ELim(self):
        avaliable_r = self.non_forgetable_r | self.signature_r
        edgesCandidate = set([])
        # collect all edges has form $\neg D_1\sqcup \cdots\sqcup \neg D_n$.
        for e in self.sub_H.get_backward_star(-1):
            if not {n for n in self.sub_H.get_hyperedge_tail(e) if isinstance(n, int)}:
                edgesCandidate.add(e)

        # all_edges: record all conjunct D applied for rule conjD-ELim
        all_edges = copy.deepcopy(edgesCandidate)
        edgesCandidate -= self.sub_H.isolated_choices(edgesCandidate)
        while True:
            newEdges = set([])
            # in creation order (run-independent: of equal conclusions the first derivation
            # is recorded, and the order fixes the ids of the new clauses)
            for e in sorted(edgesCandidate, key=_edge_order):
                newEdges.update(self.sub_H.D_Elim_for_e(e, avaliable_r))

            edgesCandidate = set([])
            for e in newEdges & self.sub_H.get_backward_star(-1):
                # collect new generated edges of the form $\neg D_1\sqcup \cdots\sqcup \neg D_n$.
                if not {n for n in self.sub_H.get_hyperedge_tail(e) if isinstance(n, int)}:
                    edgesCandidate.add(e)
                    all_edges.add(e)

            if not edgesCandidate:
                break

        # delete all edges has form $\neg D_1\sqcup \cdots\sqcup \neg D_n$.
        for e in all_edges:
            self.sub_H.remove_hyperedge(e)

    def D_prop(self, type_delete=False):
        subHDefiners = set([])
        for n in self.sub_H.get_node_set():
            if isinstance(n, str):
                if n[0] != 'D':
                    # a concept written by conD-Elim (A r.bot) or D-Prop, not a definer
                    continue
                if not type_delete:
                    subHDefiners.add(n)
            elif isinstance(n, frozenset):
                D, _ = self.get_role_and_definer(n)
                assert D[0] == 'D'
                # if not type_delete or self.sub_H.has_node(D):
                subHDefiners.add(D)

        log("D_prop", len(subHDefiners), len(self.sub_H.sig_r))
        self.sub_H.D_prop(subHDefiners)

    def main(self, path_gm_star=None, path_gm=None, path_dm_clauses=None):
        """Compute gm*_Sigma(O) (and optionally gm_Sigma(O) and the traced clauses of the
        deductive module) for the loaded clauses and signature.

        Returns a dict with statistics. Raises GeMoTimeout if a step times out."""
        # clear computation results of other signatures
        self.clear()

        start_time = time.time()
        # star module
        available_edges_star = self.star_module(self.signature_r, self.signature_c)
        l_star = len(available_edges_star)
        log("star:", l_star)
        available_edges_star = self.subsumption_minimal(available_edges_star)

        # roles outside the signature that occur in the star module (role literals Q r.D are
        # always positive, i.e. in the heads); D_Sigma(O) is computed for these roles
        # Def. 4 (i): only the role literals of clauses in cl_Sigma(O) (the clauses kept by
        # renew_subH) can be premises of the role elimination
        self.cl_sigma_role_literals = set([])
        for e_id in available_edges_star:
            if not any(self.Rol_D_parents_all_not_in_Sig(n) for n in self.get_hyperedge_tail(e_id)):
                self.cl_sigma_role_literals.update(n for n in self.get_hyperedge_head(e_id)
                                                   if isinstance(n, frozenset))
        # Only roles with an existential literal E r.D in cl_Sigma(O): both forms of the r-Rule
        # (Fig. 2) need an existential premise, and role elimination never creates a role
        # literal (conclusions consist of literals of their premises), so the conflicts of a
        # role with universal literals only would never be used. They are not needed elsewhere
        # either: their definers have their only literal under r (split_shared_definers), the
        # clauses with r are deleted by step_r_Res, and the conflicts then refer to no
        # definer and are deleted (delete_unreferenced_definers); conD-Elim (Op1) uses roles
        # of the signature only. (Inside pre[r] every role is saturated, unchanged.)
        rolesInStarModule = {self.get_role(n) for n in self.cl_sigma_role_literals if 'E' in n}
        rolesInStarModule -= set(self.signature_r)

        flag_Sr = self.compute_Sr(available_edges_star, rolesInStarModule)
        if flag_Sr == False:
            raise GeMoTimeout("time out in computing D_Sigma(O) (role isolation)")

        # for each signature, we compute general module over a new sub_H by copying related clauses
        self.renew_subH(available_edges_star)

        # doing r_Res step
        edges_after_r_res = self.step_r_Res(self.result_conjunctD)
        if edges_after_r_res is False:
            raise GeMoTimeout("time out in computing the role elimination step")
        l_after_r_res = len(edges_after_r_res)

        # delete subsumed clauses and the clauses of definers no longer referred to (role
        # elimination deleted their literals) before the concept names are eliminated: the
        # A-Rule would otherwise resolve over clauses that are deleted afterwards anyway, which
        # can be exponential (e.g. A <= bot with A <= E r.Z_i, A <= E s.Z_i, Z_1 n ... n Z_n <=
        # bot). Both deletions keep the clause set Sigma-inseparable (subsumption: equivalent;
        # a definer occurring only negatively can be interpreted as empty), and they would be
        # applied after the concept elimination anyway (forget_new, below)
        self.simplify()

        # doing A-Res step
        flag_success = self.step_A_Res()
        log('len edges after r_Res', l_after_r_res)
        if not flag_success:
            raise GeMoTimeout("time out in computing the concept elimination step")

        self.delete_unreferenced_definers()

        size_gm, len_gm, max_gm = self.sub_H.getLength()
        if path_gm:
            # gm_Sigma(O) of Theorem 4: definers replaced by C_D, no optimisation
            self.sub_H.hypergraph2ont(path_gm, 'gmStar')

        # optimization step (Thm. 5): Op1, then Op2, then the processing of Thm. 4
        self.D_ELim()
        # conD-Elim may derive clauses (e.g. C <= bot) that subsume whole branches: delete them
        # (and the clauses of definers no longer referred to) before D-Prop expands them. Both
        # deletions keep the clause set equivalent (modulo the deleted definers), so D-Prop
        # still applies to it.
        self.simplify()
        self.D_prop()
        # D-Prop may weaken restrictions, so delete subsumed clauses again. Deleting a clause
        # Q r.D can leave clauses with not D that nothing refers to; deleting those can make
        # D-Prop applicable to further definers (their mixed clauses not D u not D' u C are
        # gone). Repeat while D-Prop eliminates definers (at most once per definer).
        while self.simplify():
            definers = self.definers_in_edges()
            if not definers:
                break
            self.D_prop()
            if self.definers_in_edges() == definers:
                break
        size_gm_new, len_gm_new, max_gm_new = self.sub_H.getLength()

        len_DefinersLeft = len(self.definers_in_edges())

        # save gm^* module
        if path_gm_star:
            self.sub_H.hypergraph2ont(path_gm_star, 'gmStar')

        # compute deductive module
        Pe_deductM = self.mapback2sub_ont() if self.trace_deductive_module else set()
        size_deductM, len_deductM, max_deductM = self.getDeductLength(Pe_deductM)
        log('length fo gm', len_gm)
        log('len edges gm^*', len_gm_new)
        log('number of definers left in gm^*:', len_DefinersLeft)
        log("length of Deductive module:", len_deductM)

        log(f"finished in {time.time() - start_time}s!")
        return {
            "star_module_clauses": l_star,
            "gm": {"clauses": size_gm, "length": len_gm, "max_axiom_length": max_gm},
            "gm_star": {"clauses": size_gm_new, "length": len_gm_new, "max_axiom_length": max_gm_new,
                        "definers_left": len_DefinersLeft},
            "deductive_module_clauses": sorted(Pe_deductM),
        }

    def load_signature(self, path_sig, classes=None, roles=None, aliases=None):
        """Read a signature file and set signature_c / signature_r.

        Format of the original prototype: line 1 = concept names, line 2 = role names,
        separated by spaces or tabs, written with or without <...>. The two lines are typed
        strictly: a name on line 1 is used only as a concept name, a name on line 2 only as a
        role name. Names on further lines are concept names if the ontology has such a class,
        otherwise role names if it has such an object property.

        classes / roles: the class and object property IRIs of the ontology (imports closure,
        declarations included), as reported by GemoTools snapshot; default: the names of the
        clauses. aliases: {('C' | 'R', IRI of the ontology): name used for it in the clauses}
        (names renamed by GemoTools snapshot). Names are resolved in the namespace of the
        ontology only, so an internal alias given as a name is not a name of the ontology.

        Returns the names that are not a concept name (line 1), not a role name (line 2) or
        neither (further lines) of the ontology; they are ignored."""
        aliases = aliases or {}
        if classes is None:
            classes = set(self.concepts2id) | {OWL_THING, OWL_NOTHING}
        if roles is None:
            roles = set(self.roles2id)
        with open(path_sig, 'r', encoding='utf-8-sig', newline='') as f:
            lines = re.split(r"\r\n|\n|\r", f.read())

        concepts, role_ids, unknown = set(), set(), []
        for i, line in enumerate(lines):
            for name in re.split(r"[ \t\f\v]+", line):
                if not name:
                    continue
                bracketed = name.startswith('<') and name.endswith('>')
                if bracketed:
                    name = name[1:-1]
                # names of the ontology first: <owl:Thing> is an IRI like any other, distinct
                # from owl:Thing (http://www.w3.org/2002/07/owl#Thing); only the built-in IRIs
                # and the unbracketed shorthands owl:Thing / owl:Nothing (if the ontology has
                # no class or role with that IRI) are the constants
                constant = name in _CONSTANTS or (not bracketed and name in _SHORTHANDS and name not in classes
                                                  and name not in roles)
                is_c = i != 1 and (name in classes or constant)
                is_r = i == 1 or (i > 1 and not is_c)
                if is_c:
                    c_id = self.concepts2id.get(aliases.get(('C', name), name))
                    if c_id is not None:   # otherwise the class has no logical use in cl(O)
                        concepts.add(c_id)
                elif is_r and name in roles:
                    r_id = self.roles2id.get(aliases.get(('R', name), name))
                    if r_id is not None:
                        role_ids.add(r_id)
                else:
                    unknown.append(name)

        self.signature_c = frozenset(concepts)
        self.signature_r = frozenset(role_ids)
        return unknown


# owl:Thing / owl:Nothing: always part of the signature
_CONSTANTS = (OWL_THING, OWL_NOTHING)
_SHORTHANDS = ("owl:Thing", "owl:Nothing")


class GeMoTimeout(Exception):
    pass
