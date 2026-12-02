import QCertBench.QDETBAL.Main
import QCertBench.QDETBAL.Sanity

/-!
# QDETBAL: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.QDETBAL.statement
#print axioms QCertBench.QDETBAL.adjointForms
#print axioms QCertBench.QDETBAL.traceGenerator
#print axioms QCertBench.QDETBAL.gibbsFixedPoint
#print axioms QCertBench.QDETBAL.approxDetailedBalance
#print axioms QCertBench.QDETBAL.temmeFixedPoint
#print axioms QCertBench.QDETBAL.temmeCriterion
#print axioms QCertBench.QDETBAL.relation
#print axioms QCertBench.QDETBAL.hasDerivAt_trace_superExp
#print axioms QCertBench.QDETBAL.basisCondition_iff
#print axioms QCertBench.QDETBAL.isDetailedBalance_iff
#print axioms QCertBench.QDETBAL.gibbsFixedPoint_nontrivial
#print axioms QCertBench.QDETBAL.Sanity.temmeFixedPoint_printed_false
#print axioms QCertBench.QDETBAL.Sanity.detailedBalance_depol
#print axioms QCertBench.QDETBAL.Sanity.gibbsFixedPoint_hypotheses
#print axioms QCertBench.QDETBAL.Sanity.temmeCriterion_hypotheses
#print axioms QCertBench.QDETBAL.Sanity.norm22_id
#print axioms QCertBench.QDETBAL.Sanity.mpow_half_mul_self
