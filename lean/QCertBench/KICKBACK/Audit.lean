import QCertBench.KICKBACK.Main

/-!
# KICKBACK: axiom audit

Prints the axioms of the main theorem and of the claims it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.KICKBACK.statement
#print axioms QCertBench.KICKBACK.kickback
#print axioms QCertBench.KICKBACK.kickback_pow
#print axioms QCertBench.KICKBACK.interference
#print axioms QCertBench.KICKBACK.condOp_model
#print axioms QCertBench.KICKBACK.kickback_family
#print axioms QCertBench.KICKBACK.bit_oracle_kickback
