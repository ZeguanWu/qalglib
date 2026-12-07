import QAlgLib.PHASEREFL.Main

/-!
# PHASEREFL: axiom audit

Prints the axioms the main theorem depends on. Accepted code may use only `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.PHASEREFL.statement
#print axioms QAlgLib.PHASEREFL.lemma5_all
#print axioms QAlgLib.PHASEREFL.blochR_eq
#print axioms QAlgLib.PHASEREFL.genQ_mem
