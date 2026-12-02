import QCertBench.RANDDEPHASE.Main
import QCertBench.RANDDEPHASE.Sanity

/-!
# RANDDEPHASE: axiom audit

Prints the axioms of the main theorem, of each claim, and of the sanity results. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.RANDDEPHASE.statement
#print axioms QCertBench.RANDDEPHASE.charFunForm
#print axioms QCertBench.RANDDEPHASE.dephasing
#print axioms QCertBench.RANDDEPHASE.population
#print axioms QCertBench.RANDDEPHASE.coherence
#print axioms QCertBench.RANDDEPHASE.coherence_bound
#print axioms QCertBench.RANDDEPHASE.uniformTime
#print axioms QCertBench.RANDDEPHASE.Sanity.dephasing_hyps
#print axioms QCertBench.RANDDEPHASE.Sanity.coherence_hyps
#print axioms QCertBench.RANDDEPHASE.Sanity.sso12_point_value
#print axioms QCertBench.RANDDEPHASE.Sanity.sso12_other_value
