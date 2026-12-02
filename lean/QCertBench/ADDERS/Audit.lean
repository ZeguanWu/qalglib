import QCertBench.ADDERS.Main

/-!
# ADDERS: axiom audit

Prints the axioms of the main theorem and of the claims it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.ADDERS.statement
#print axioms QCertBench.ADDERS.carry_sum
#print axioms QCertBench.ADDERS.plain_adder
#print axioms QCertBench.ADDERS.plain_adder_wrap
#print axioms QCertBench.ADDERS.subtractor_claim
#print axioms QCertBench.ADDERS.modular_adder
#print axioms QCertBench.ADDERS.gate_set
#print axioms QCertBench.ADDERS.linear_size
#print axioms QCertBench.ADDERS.act_adderOn
#print axioms QCertBench.ADDERS.act_subOn
#print axioms QCertBench.ADDERS.act_modAdderOn
