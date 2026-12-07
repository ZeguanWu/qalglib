import QAlgLib.ADDERS.Main

/-!
# ADDERS: axiom audit

Prints the axioms of the main theorem and of the claims it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.ADDERS.statement
#print axioms QAlgLib.ADDERS.carry_sum
#print axioms QAlgLib.ADDERS.plain_adder
#print axioms QAlgLib.ADDERS.plain_adder_wrap
#print axioms QAlgLib.ADDERS.subtractor_claim
#print axioms QAlgLib.ADDERS.modular_adder
#print axioms QAlgLib.ADDERS.gate_set
#print axioms QAlgLib.ADDERS.linear_size
#print axioms QAlgLib.ADDERS.act_adderOn
#print axioms QAlgLib.ADDERS.act_subOn
#print axioms QAlgLib.ADDERS.act_modAdderOn
