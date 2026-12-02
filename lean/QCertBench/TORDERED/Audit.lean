import QCertBench.TORDERED.Main

/-!
# TORDERED: axiom audit

Prints the axioms of the main theorem and of the results it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.TORDERED.statement
#print axioms QCertBench.TORDERED.existsUnique
#print axioms QCertBench.TORDERED.constantCase
#print axioms QCertBench.TORDERED.multiplicative
#print axioms QCertBench.TORDERED.lemma1
#print axioms QCertBench.TORDERED.lemma3
#print axioms QCertBench.TORDERED.corollary5
#print axioms QCertBench.TORDERED.Linear.exists_global
#print axioms QCertBench.TORDERED.Linear.eqOn_of_solWithin
