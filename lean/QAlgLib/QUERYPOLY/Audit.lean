import QAlgLib.QUERYPOLY.Main
import QAlgLib.QUERYPOLY.Sanity

/-!
# QUERYPOLY: axiom audit

Prints the axioms of the main theorem, of its parts, of the route lemmas later items can reuse, and
of the checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md rule 2).
-/

#print axioms QAlgLib.QUERYPOLY.statement
#print axioms QAlgLib.QUERYPOLY.queryStep_claim
#print axioms QAlgLib.QUERYPOLY.statesBeforeQueries_claim
#print axioms QAlgLib.QUERYPOLY.lemma41_claim
#print axioms QAlgLib.QUERYPOLY.lemma41Linear_claim
#print axioms QAlgLib.QUERYPOLY.lemma42_claim
#print axioms QAlgLib.QUERYPOLY.isMultilinear_mlin
#print axioms QAlgLib.QUERYPOLY.totalDegree_mlin_le
#print axioms QAlgLib.QUERYPOLY.eval_mlin
#print axioms QAlgLib.QUERYPOLY.eval_reP
#print axioms QAlgLib.QUERYPOLY.eval_imP
#print axioms QAlgLib.QUERYPOLY.bitQuery_mulVec
#print axioms QAlgLib.QUERYPOLY.linearFinal_polyVec
#print axioms QAlgLib.QUERYPOLY.stateAfter_eq_linearFinal
#print axioms QAlgLib.QUERYPOLY.probIn_eq_outcomeProb
#print axioms QAlgLib.QUERYPOLY.noQuery_lemma41
#print axioms QAlgLib.QUERYPOLY.oneQuery_lemma41
#print axioms QAlgLib.QUERYPOLY.oneQuery_degree_attained
#print axioms QAlgLib.QUERYPOLY.oneQuery_prob
#print axioms QAlgLib.QUERYPOLY.and_totalDegree
#print axioms QAlgLib.QUERYPOLY.sq_not_multilinear
#print axioms QAlgLib.QUERYPOLY.twoBit_lemma42
#print axioms QAlgLib.QUERYPOLY.twoBit_degree_attained
