import QCertBench.UNCOMPUTE.Main

/-!
# UNCOMPUTE: axiom audit

Prints the axioms of the main theorem and of the claims it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.UNCOMPUTE.statement
#print axioms QCertBench.UNCOMPUTE.uncompute_copy
#print axioms QCertBench.UNCOMPUTE.uncompute_error
#print axioms QCertBench.UNCOMPUTE.uncompute_controlled
#print axioms QCertBench.UNCOMPUTE.garbage_free_simulation
#print axioms QCertBench.UNCOMPUTE.act_bennett
