import QCertBench.PWGIBBS.Main
import QCertBench.PWGIBBS.Sanity

/-!
# PWGIBBS: axiom audit

Prints the axioms the main theorem and the `Sanity` refutations depend on. Accepted code may use
only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.PWGIBBS.statement
#print axioms QCertBench.PWGIBBS.Sanity.gibbs4_refuted
#print axioms QCertBench.PWGIBBS.Sanity.gibbs5_refuted
#print axioms QCertBench.PWGIBBS.Sanity.gibbs6_refuted
#print axioms QCertBench.PWGIBBS.Sanity.beta_zero
#print axioms QCertBench.PWGIBBS.Sanity.two_energies
