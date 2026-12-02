import QCertBench.PHASEREFL.Main

/-!
# PHASEREFL: axiom audit

Prints the axioms the main theorem depends on. Accepted code may use only `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.PHASEREFL.statement
#print axioms QCertBench.PHASEREFL.lemma5_all
#print axioms QCertBench.PHASEREFL.blochR_eq
#print axioms QCertBench.PHASEREFL.genQ_mem
