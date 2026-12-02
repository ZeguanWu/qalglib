import QCertBench.CROT.Main

/-!
# CROT: axiom audit

Prints the axioms of the main theorem and of the claims it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.CROT.statement
#print axioms QCertBench.CROT.ry_convention
#print axioms QCertBench.CROT.multiplexed_rotation
#print axioms QCertBench.CROT.controlled_rotation
#print axioms QCertBench.CROT.computed_rotation
#print axioms QCertBench.CROT.amplitude_rotation
#print axioms QCertBench.CROT.eigenvalue_inversion
