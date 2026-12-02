import QCertBench.MEDMEANS.Main
import QCertBench.MEDMEANS.Sanity

/-!
# MEDMEANS: axiom audit

Prints the axioms of the main theorem `statement`, of its four parts, of the grouping lemmas and of
the sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.MEDMEANS.statement

#print axioms QCertBench.MEDMEANS.groupChebyshev
#print axioms QCertBench.MEDMEANS.medianOfMeans
#print axioms QCertBench.MEDMEANS.medianOfMeansIID
#print axioms QCertBench.MEDMEANS.medianOfMeansDelta
#print axioms QCertBench.MEDMEANS.iIndepFun_groups
#print axioms QCertBench.MEDMEANS.iIndepFun_groupMean
#print axioms QCertBench.MEDMEANS.prob_half_le
#print axioms QCertBench.MEDMEANS.choose_mul_pow_le

#print axioms QCertBench.MEDMEANS.Sanity.hyps
#print axioms QCertBench.MEDMEANS.Sanity.momFar_one
#print axioms QCertBench.MEDMEANS.Sanity.momFar_const
