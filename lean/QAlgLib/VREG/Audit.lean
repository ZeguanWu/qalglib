import QAlgLib.VREG.Main
import QAlgLib.VREG.Sanity

/-!
# VREG: axiom audit

Prints the axioms of the main theorem, of its sixteen parts, and of the checks in `Sanity.lean`.
Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.VREG.statement
#print axioms QAlgLib.VREG.register
#print axioms QAlgLib.VREG.siteOperators
#print axioms QAlgLib.VREG.siteProducts
#print axioms QAlgLib.VREG.productStates
#print axioms QAlgLib.VREG.tensorSplit
#print axioms QAlgLib.VREG.partition
#print axioms QAlgLib.VREG.partialTrace_claim
#print axioms QAlgLib.VREG.postMeasurement
#print axioms QAlgLib.VREG.splits
#print axioms QAlgLib.VREG.splitOperators
#print axioms QAlgLib.VREG.finRegisters
#print axioms QAlgLib.VREG.relabel_claim
#print axioms QAlgLib.VREG.relabelFunctor
#print axioms QAlgLib.VREG.circuitBridge
#print axioms QAlgLib.VREG.densityBridge
#print axioms QAlgLib.VREG.invariance
#print axioms QAlgLib.VREG.onSite_fin1_X
#print axioms QAlgLib.VREG.bell_measure_zero
#print axioms QAlgLib.VREG.bell_reduced
#print axioms QAlgLib.VREG.onSet_bool_Z
#print axioms QAlgLib.VREG.relabel_bool_Z
