import QAlgLib.MEANBOUNDED.Main
import QAlgLib.MEANBOUNDED.Sanity

/-!
# MEANBOUNDED: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.MEANBOUNDED.statement
#print axioms QAlgLib.MEANBOUNDED.meanBounded
#print axioms QAlgLib.MEANBOUNDED.meanL2
#print axioms QAlgLib.MEANBOUNDED.meanVar
#print axioms QAlgLib.MEANBOUNDED.correspondence
#print axioms QAlgLib.MEANBOUNDED.psiState
#print axioms QAlgLib.MEANBOUNDED.runCounts
#print axioms QAlgLib.MEANBOUNDED.theorem3
#print axioms QAlgLib.MEANBOUNDED.median_core
#print axioms QAlgLib.MEANBOUNDED.eval_runProg
#print axioms QAlgLib.MEANBOUNDED.act_muxRy
#print axioms QAlgLib.MEANBOUNDED.l2_error
#print axioms QAlgLib.MEANBOUNDED.l2_fail
#print axioms QAlgLib.MEANBOUNDED.medOf_isMedian
#print axioms QAlgLib.MEANBOUNDED.sampleProb_eq
#print axioms QAlgLib.MEANBOUNDED.part_fail
#print axioms QAlgLib.MEANBOUNDED.var_fail
#print axioms QAlgLib.MEANBOUNDED.var_cost
#print axioms QAlgLib.MEANBOUNDED.Sanity.meanBounded_nonvacuous
#print axioms QAlgLib.MEANBOUNDED.Sanity.meanL2_nonvacuous
#print axioms QAlgLib.MEANBOUNDED.Sanity.meanVar_nonvacuous
