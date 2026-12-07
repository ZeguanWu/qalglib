import QAlgLib.DME.Main
import QAlgLib.DME.Sanity

/-!
# DME: audit

Prints the axioms of the main theorem, of its six parts, of the per-step and `n`-step bounds, and of
the sanity checks. Expected: `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms QAlgLib.DME.statement
#print axioms QAlgLib.DME.partialSwap
#print axioms QAlgLib.DME.eq94
#print axioms QAlgLib.DME.oneStep
#print axioms QAlgLib.DME.channels
#print axioms QAlgLib.DME.stepError
#print axioms QAlgLib.DME.theorem1
#print axioms QAlgLib.DME.diamondNorm_step_le
#print axioms QAlgLib.DME.diamondDist_lmr_le
#print axioms QAlgLib.DME.target_far
#print axioms QAlgLib.DME.hypotheses
