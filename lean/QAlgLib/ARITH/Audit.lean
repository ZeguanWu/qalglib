import QAlgLib.ARITH.Main

/-!
# ARITH: axiom audit

Prints the axioms of the main theorem and of the claims it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.ARITH.statement
#print axioms QAlgLib.ARITH.toffoli_gate
#print axioms QAlgLib.ARITH.reversible_simulation
#print axioms QAlgLib.ARITH.act_revCircuit
