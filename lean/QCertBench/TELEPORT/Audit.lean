import QCertBench.TELEPORT.Main

/-!
# TELEPORT: axiom audit

Prints the axioms of the main theorem and of the claims it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.TELEPORT.statement
#print axioms QCertBench.TELEPORT.locality
#print axioms QCertBench.TELEPORT.aliceOp
#print axioms QCertBench.TELEPORT.bobOp
#print axioms QCertBench.TELEPORT.eq129
#print axioms QCertBench.TELEPORT.eq130
#print axioms QCertBench.TELEPORT.eq131
#print axioms QCertBench.TELEPORT.eq132
#print axioms QCertBench.TELEPORT.blockForm
#print axioms QCertBench.TELEPORT.outcomes
#print axioms QCertBench.TELEPORT.bobState
#print axioms QCertBench.TELEPORT.recovery
