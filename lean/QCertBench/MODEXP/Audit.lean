import QCertBench.MODEXP.Main

/-!
# MODEXP: axiom audit

Prints the axioms of the main theorem and of the claims it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.MODEXP.statement
#print axioms QCertBench.MODEXP.inverse_exists
#print axioms QCertBench.MODEXP.ctrl_mult
#print axioms QCertBench.MODEXP.stage_claim
#print axioms QCertBench.MODEXP.mod_exp
#print axioms QCertBench.MODEXP.mod_exp_zero
#print axioms QCertBench.MODEXP.superposition
#print axioms QCertBench.MODEXP.gate_set_claim
#print axioms QCertBench.MODEXP.qubit_count
#print axioms QCertBench.MODEXP.exact_size
#print axioms QCertBench.MODEXP.cubic_size
#print axioms QCertBench.MODEXP.act_ctrlMultOn
#print axioms QCertBench.MODEXP.act_stageOn
#print axioms QCertBench.MODEXP.act_expOn
