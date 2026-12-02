import QCertBench.QUERYPOLY.Main
import QCertBench.QUERYPOLY.Sanity

/-!
# QUERYPOLY: axiom audit

Prints the axioms of the main theorem, of its parts, of the route lemmas later items can reuse, and
of the checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md rule 2).
-/

#print axioms QCertBench.QUERYPOLY.statement
#print axioms QCertBench.QUERYPOLY.queryStep_claim
#print axioms QCertBench.QUERYPOLY.statesBeforeQueries_claim
#print axioms QCertBench.QUERYPOLY.lemma41_claim
#print axioms QCertBench.QUERYPOLY.lemma41Linear_claim
#print axioms QCertBench.QUERYPOLY.lemma42_claim
#print axioms QCertBench.QUERYPOLY.isMultilinear_mlin
#print axioms QCertBench.QUERYPOLY.totalDegree_mlin_le
#print axioms QCertBench.QUERYPOLY.eval_mlin
#print axioms QCertBench.QUERYPOLY.eval_reP
#print axioms QCertBench.QUERYPOLY.eval_imP
#print axioms QCertBench.QUERYPOLY.bitQuery_mulVec
#print axioms QCertBench.QUERYPOLY.linearFinal_polyVec
#print axioms QCertBench.QUERYPOLY.stateAfter_eq_linearFinal
#print axioms QCertBench.QUERYPOLY.probIn_eq_outcomeProb
#print axioms QCertBench.QUERYPOLY.noQuery_lemma41
#print axioms QCertBench.QUERYPOLY.oneQuery_lemma41
#print axioms QCertBench.QUERYPOLY.oneQuery_degree_attained
#print axioms QCertBench.QUERYPOLY.oneQuery_prob
#print axioms QCertBench.QUERYPOLY.and_totalDegree
#print axioms QCertBench.QUERYPOLY.sq_not_multilinear
#print axioms QCertBench.QUERYPOLY.twoBit_lemma42
#print axioms QCertBench.QUERYPOLY.twoBit_degree_attained
