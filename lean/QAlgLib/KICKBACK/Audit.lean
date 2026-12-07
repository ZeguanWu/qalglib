import QAlgLib.KICKBACK.Main

/-!
# KICKBACK: axiom audit

Prints the axioms of the main theorem and of the claims it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.KICKBACK.statement
#print axioms QAlgLib.KICKBACK.kickback
#print axioms QAlgLib.KICKBACK.kickback_pow
#print axioms QAlgLib.KICKBACK.interference
#print axioms QAlgLib.KICKBACK.condOp_model
#print axioms QAlgLib.KICKBACK.kickback_family
#print axioms QAlgLib.KICKBACK.bit_oracle_kickback
