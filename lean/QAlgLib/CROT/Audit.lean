import QAlgLib.CROT.Main

/-!
# CROT: axiom audit

Prints the axioms of the main theorem and of the claims it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.CROT.statement
#print axioms QAlgLib.CROT.ry_convention
#print axioms QAlgLib.CROT.multiplexed_rotation
#print axioms QAlgLib.CROT.controlled_rotation
#print axioms QAlgLib.CROT.computed_rotation
#print axioms QAlgLib.CROT.amplitude_rotation
#print axioms QAlgLib.CROT.eigenvalue_inversion
