import QAlgLib.QDETBAL.Main
import QAlgLib.QDETBAL.Sanity

/-!
# QDETBAL: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.QDETBAL.statement
#print axioms QAlgLib.QDETBAL.adjointForms
#print axioms QAlgLib.QDETBAL.traceGenerator
#print axioms QAlgLib.QDETBAL.gibbsFixedPoint
#print axioms QAlgLib.QDETBAL.approxDetailedBalance
#print axioms QAlgLib.QDETBAL.temmeFixedPoint
#print axioms QAlgLib.QDETBAL.temmeCriterion
#print axioms QAlgLib.QDETBAL.relation
#print axioms QAlgLib.QDETBAL.hasDerivAt_trace_superExp
#print axioms QAlgLib.QDETBAL.basisCondition_iff
#print axioms QAlgLib.QDETBAL.isDetailedBalance_iff
#print axioms QAlgLib.QDETBAL.gibbsFixedPoint_nontrivial
#print axioms QAlgLib.QDETBAL.Sanity.temmeFixedPoint_printed_false
#print axioms QAlgLib.QDETBAL.Sanity.detailedBalance_depol
#print axioms QAlgLib.QDETBAL.Sanity.gibbsFixedPoint_hypotheses
#print axioms QAlgLib.QDETBAL.Sanity.temmeCriterion_hypotheses
#print axioms QAlgLib.QDETBAL.Sanity.norm22_id
#print axioms QAlgLib.QDETBAL.Sanity.mpow_half_mul_self
