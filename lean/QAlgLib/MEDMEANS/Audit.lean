import QAlgLib.MEDMEANS.Main
import QAlgLib.MEDMEANS.Sanity

/-!
# MEDMEANS: axiom audit

Prints the axioms of the main theorem `statement`, of its four parts, of the grouping lemmas and of
the sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.MEDMEANS.statement

#print axioms QAlgLib.MEDMEANS.groupChebyshev
#print axioms QAlgLib.MEDMEANS.medianOfMeans
#print axioms QAlgLib.MEDMEANS.medianOfMeansIID
#print axioms QAlgLib.MEDMEANS.medianOfMeansDelta
#print axioms QAlgLib.MEDMEANS.iIndepFun_groups
#print axioms QAlgLib.MEDMEANS.iIndepFun_groupMean
#print axioms QAlgLib.MEDMEANS.prob_half_le
#print axioms QAlgLib.MEDMEANS.choose_mul_pow_le

#print axioms QAlgLib.MEDMEANS.Sanity.hyps
#print axioms QAlgLib.MEDMEANS.Sanity.momFar_one
#print axioms QAlgLib.MEDMEANS.Sanity.momFar_const
