import QAlgLib.DENSITY.Main
import QAlgLib.DENSITY.Sanity

/-!
# DENSITY: axiom audit

Prints the axioms of the main theorem and of its six parts, and of the checks in `Sanity.lean`.
Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.DENSITY.statement
#print axioms QAlgLib.DENSITY.states
#print axioms QAlgLib.DENSITY.evolution
#print axioms QAlgLib.DENSITY.born
#print axioms QAlgLib.DENSITY.partialTrace
#print axioms QAlgLib.DENSITY.subsystem
#print axioms QAlgLib.DENSITY.purification
#print axioms QAlgLib.DENSITY.isDensity_maxMixed
#print axioms QAlgLib.DENSITY.isDensity_kron
#print axioms QAlgLib.DENSITY.maxEnt_isPurification
#print axioms QAlgLib.DENSITY.norm_maxEnt
#print axioms QAlgLib.DENSITY.rank_maxMixed
#print axioms QAlgLib.DENSITY.not_exists_isPurification_one
#print axioms QAlgLib.DENSITY.trB_kron_outer
#print axioms QAlgLib.DENSITY.maxEnt_eq_sum
