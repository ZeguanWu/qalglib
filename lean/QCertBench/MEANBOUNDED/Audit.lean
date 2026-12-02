import QCertBench.MEANBOUNDED.Main
import QCertBench.MEANBOUNDED.Sanity

/-!
# MEANBOUNDED: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.MEANBOUNDED.statement
#print axioms QCertBench.MEANBOUNDED.meanBounded
#print axioms QCertBench.MEANBOUNDED.meanL2
#print axioms QCertBench.MEANBOUNDED.meanVar
#print axioms QCertBench.MEANBOUNDED.correspondence
#print axioms QCertBench.MEANBOUNDED.psiState
#print axioms QCertBench.MEANBOUNDED.runCounts
#print axioms QCertBench.MEANBOUNDED.theorem3
#print axioms QCertBench.MEANBOUNDED.median_core
#print axioms QCertBench.MEANBOUNDED.eval_runProg
#print axioms QCertBench.MEANBOUNDED.act_muxRy
#print axioms QCertBench.MEANBOUNDED.l2_error
#print axioms QCertBench.MEANBOUNDED.l2_fail
#print axioms QCertBench.MEANBOUNDED.medOf_isMedian
#print axioms QCertBench.MEANBOUNDED.sampleProb_eq
#print axioms QCertBench.MEANBOUNDED.part_fail
#print axioms QCertBench.MEANBOUNDED.var_fail
#print axioms QCertBench.MEANBOUNDED.var_cost
#print axioms QCertBench.MEANBOUNDED.Sanity.meanBounded_nonvacuous
#print axioms QCertBench.MEANBOUNDED.Sanity.meanL2_nonvacuous
#print axioms QCertBench.MEANBOUNDED.Sanity.meanVar_nonvacuous
