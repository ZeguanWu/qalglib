import QAlgLib.RANDDEPHASE.Main
import QAlgLib.RANDDEPHASE.Sanity

/-!
# RANDDEPHASE: axiom audit

Prints the axioms of the main theorem, of each claim, and of the sanity results. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.RANDDEPHASE.statement
#print axioms QAlgLib.RANDDEPHASE.charFunForm
#print axioms QAlgLib.RANDDEPHASE.dephasing
#print axioms QAlgLib.RANDDEPHASE.population
#print axioms QAlgLib.RANDDEPHASE.coherence
#print axioms QAlgLib.RANDDEPHASE.coherence_bound
#print axioms QAlgLib.RANDDEPHASE.uniformTime
#print axioms QAlgLib.RANDDEPHASE.Sanity.dephasing_hyps
#print axioms QAlgLib.RANDDEPHASE.Sanity.coherence_hyps
#print axioms QAlgLib.RANDDEPHASE.Sanity.sso12_point_value
#print axioms QAlgLib.RANDDEPHASE.Sanity.sso12_other_value
