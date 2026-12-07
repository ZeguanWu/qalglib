import QAlgLib.DUHAMEL.Main

/-!
# DUHAMEL: axiom audit

Prints the axioms of the main theorem and of the lemmas it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.DUHAMEL.statement
#print axioms QAlgLib.DUHAMEL.prop113
#print axioms QAlgLib.DUHAMEL.variation
#print axioms QAlgLib.DUHAMEL.eq_evol_of_solvesOn
#print axioms QAlgLib.DUHAMEL.norm_evol_le_one
