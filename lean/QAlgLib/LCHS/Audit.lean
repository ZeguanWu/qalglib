import QAlgLib.LCHS.Main

/-!
# LCHS: axiom audit

Prints the axioms of the main theorem and of the results it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.LCHS.statement
#print axioms QAlgLib.LCHS.theorem1
#print axioms QAlgLib.LCHS.lemma5
#print axioms QAlgLib.LCHS.lemma4
#print axioms QAlgLib.LCHS.shift
#print axioms QAlgLib.LCHS.decomposition
#print axioms QAlgLib.LCHS.theorem1_pos
#print axioms QAlgLib.LCHS.theorem1_psd
#print axioms QAlgLib.LCHS.norm_pvTrunc_le
#print axioms QAlgLib.LCHS.hasDerivAt_prop
#print axioms QAlgLib.LCHS.norm_texp_le_of_dissipative
