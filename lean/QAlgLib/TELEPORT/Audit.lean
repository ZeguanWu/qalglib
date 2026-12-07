import QAlgLib.TELEPORT.Main

/-!
# TELEPORT: axiom audit

Prints the axioms of the main theorem and of the claims it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.TELEPORT.statement
#print axioms QAlgLib.TELEPORT.locality
#print axioms QAlgLib.TELEPORT.aliceOp
#print axioms QAlgLib.TELEPORT.bobOp
#print axioms QAlgLib.TELEPORT.eq129
#print axioms QAlgLib.TELEPORT.eq130
#print axioms QAlgLib.TELEPORT.eq131
#print axioms QAlgLib.TELEPORT.eq132
#print axioms QAlgLib.TELEPORT.blockForm
#print axioms QAlgLib.TELEPORT.outcomes
#print axioms QAlgLib.TELEPORT.bobState
#print axioms QAlgLib.TELEPORT.recovery
