import QCertBench.LCHS.Main

/-!
# LCHS: axiom audit

Prints the axioms of the main theorem and of the results it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.LCHS.statement
#print axioms QCertBench.LCHS.theorem1
#print axioms QCertBench.LCHS.lemma5
#print axioms QCertBench.LCHS.lemma4
#print axioms QCertBench.LCHS.shift
#print axioms QCertBench.LCHS.decomposition
#print axioms QCertBench.LCHS.theorem1_pos
#print axioms QCertBench.LCHS.theorem1_psd
#print axioms QCertBench.LCHS.norm_pvTrunc_le
#print axioms QCertBench.LCHS.hasDerivAt_prop
#print axioms QCertBench.LCHS.norm_texp_le_of_dissipative
