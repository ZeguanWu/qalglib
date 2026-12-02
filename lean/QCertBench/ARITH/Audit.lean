import QCertBench.ARITH.Main

/-!
# ARITH: axiom audit

Prints the axioms of the main theorem and of the claims it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.ARITH.statement
#print axioms QCertBench.ARITH.toffoli_gate
#print axioms QCertBench.ARITH.reversible_simulation
#print axioms QCertBench.ARITH.act_revCircuit
