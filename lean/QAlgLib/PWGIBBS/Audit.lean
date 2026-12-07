import QAlgLib.PWGIBBS.Main
import QAlgLib.PWGIBBS.Sanity

/-!
# PWGIBBS: axiom audit

Prints the axioms the main theorem and the `Sanity` refutations depend on. Accepted code may use
only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.PWGIBBS.statement
#print axioms QAlgLib.PWGIBBS.Sanity.gibbs4_refuted
#print axioms QAlgLib.PWGIBBS.Sanity.gibbs5_refuted
#print axioms QAlgLib.PWGIBBS.Sanity.gibbs6_refuted
#print axioms QAlgLib.PWGIBBS.Sanity.beta_zero
#print axioms QAlgLib.PWGIBBS.Sanity.two_energies
