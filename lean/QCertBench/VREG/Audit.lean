import QCertBench.VREG.Main
import QCertBench.VREG.Sanity

/-!
# VREG: axiom audit

Prints the axioms of the main theorem, of its sixteen parts, and of the checks in `Sanity.lean`.
Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.VREG.statement
#print axioms QCertBench.VREG.register
#print axioms QCertBench.VREG.siteOperators
#print axioms QCertBench.VREG.siteProducts
#print axioms QCertBench.VREG.productStates
#print axioms QCertBench.VREG.tensorSplit
#print axioms QCertBench.VREG.partition
#print axioms QCertBench.VREG.partialTrace_claim
#print axioms QCertBench.VREG.postMeasurement
#print axioms QCertBench.VREG.splits
#print axioms QCertBench.VREG.splitOperators
#print axioms QCertBench.VREG.finRegisters
#print axioms QCertBench.VREG.relabel_claim
#print axioms QCertBench.VREG.relabelFunctor
#print axioms QCertBench.VREG.circuitBridge
#print axioms QCertBench.VREG.densityBridge
#print axioms QCertBench.VREG.invariance
#print axioms QCertBench.VREG.onSite_fin1_X
#print axioms QCertBench.VREG.bell_measure_zero
#print axioms QCertBench.VREG.bell_reduced
#print axioms QCertBench.VREG.onSet_bool_Z
#print axioms QCertBench.VREG.relabel_bool_Z
