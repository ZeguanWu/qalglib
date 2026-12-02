import QCertBench.APPROXREFL.Main
import QCertBench.APPROXREFL.Sanity

/-!
# APPROXREFL: axiom audit

Each line must print `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms QCertBench.APPROXREFL.statement
#print axioms QCertBench.APPROXREFL.uniqueFixed
#print axioms QCertBench.APPROXREFL.estimateBits
#print axioms QCertBench.APPROXREFL.theorem6
#print axioms QCertBench.APPROXREFL.calls
#print axioms QCertBench.APPROXREFL.register
#print axioms QCertBench.APPROXREFL.Sanity.hypotheses_hold
#print axioms QCertBench.APPROXREFL.Sanity.exists_orth
#print axioms QCertBench.APPROXREFL.Sanity.exists_box
#print axioms QCertBench.APPROXREFL.Sanity.chainHyps_jump
