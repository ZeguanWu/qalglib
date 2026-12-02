import QCertBench.DUHAMEL.Main

/-!
# DUHAMEL: axiom audit

Prints the axioms of the main theorem and of the lemmas it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.DUHAMEL.statement
#print axioms QCertBench.DUHAMEL.prop113
#print axioms QCertBench.DUHAMEL.variation
#print axioms QCertBench.DUHAMEL.eq_evol_of_solvesOn
#print axioms QCertBench.DUHAMEL.norm_evol_le_one
