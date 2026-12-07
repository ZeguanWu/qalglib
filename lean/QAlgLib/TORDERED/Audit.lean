import QAlgLib.TORDERED.Main

/-!
# TORDERED: axiom audit

Prints the axioms of the main theorem and of the results it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.TORDERED.statement
#print axioms QAlgLib.TORDERED.existsUnique
#print axioms QAlgLib.TORDERED.constantCase
#print axioms QAlgLib.TORDERED.multiplicative
#print axioms QAlgLib.TORDERED.lemma1
#print axioms QAlgLib.TORDERED.lemma3
#print axioms QAlgLib.TORDERED.corollary5
#print axioms QAlgLib.TORDERED.Linear.exists_global
#print axioms QAlgLib.TORDERED.Linear.eqOn_of_solWithin
