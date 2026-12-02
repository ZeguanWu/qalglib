import QCertBench.DME.Main
import QCertBench.DME.Sanity

/-!
# DME: audit

Prints the axioms of the main theorem, of its six parts, of the per-step and `n`-step bounds, and of
the sanity checks. Expected: `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms QCertBench.DME.statement
#print axioms QCertBench.DME.partialSwap
#print axioms QCertBench.DME.eq94
#print axioms QCertBench.DME.oneStep
#print axioms QCertBench.DME.channels
#print axioms QCertBench.DME.stepError
#print axioms QCertBench.DME.theorem1
#print axioms QCertBench.DME.diamondNorm_step_le
#print axioms QCertBench.DME.diamondDist_lmr_le
#print axioms QCertBench.DME.target_far
#print axioms QCertBench.DME.hypotheses
