import QAlgLib.MODEXP.Main

/-!
# MODEXP: axiom audit

Prints the axioms of the main theorem and of the claims it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.MODEXP.statement
#print axioms QAlgLib.MODEXP.inverse_exists
#print axioms QAlgLib.MODEXP.ctrl_mult
#print axioms QAlgLib.MODEXP.stage_claim
#print axioms QAlgLib.MODEXP.mod_exp
#print axioms QAlgLib.MODEXP.mod_exp_zero
#print axioms QAlgLib.MODEXP.superposition
#print axioms QAlgLib.MODEXP.gate_set_claim
#print axioms QAlgLib.MODEXP.qubit_count
#print axioms QAlgLib.MODEXP.exact_size
#print axioms QAlgLib.MODEXP.cubic_size
#print axioms QAlgLib.MODEXP.act_ctrlMultOn
#print axioms QAlgLib.MODEXP.act_stageOn
#print axioms QAlgLib.MODEXP.act_expOn
