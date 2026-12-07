import QAlgLib.UNCOMPUTE.Main

/-!
# UNCOMPUTE: axiom audit

Prints the axioms of the main theorem and of the claims it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.UNCOMPUTE.statement
#print axioms QAlgLib.UNCOMPUTE.uncompute_copy
#print axioms QAlgLib.UNCOMPUTE.uncompute_error
#print axioms QAlgLib.UNCOMPUTE.uncompute_controlled
#print axioms QAlgLib.UNCOMPUTE.garbage_free_simulation
#print axioms QAlgLib.UNCOMPUTE.act_bennett
