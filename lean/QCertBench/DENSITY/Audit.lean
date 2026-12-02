import QCertBench.DENSITY.Main
import QCertBench.DENSITY.Sanity

/-!
# DENSITY: axiom audit

Prints the axioms of the main theorem and of its six parts, and of the checks in `Sanity.lean`.
Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.DENSITY.statement
#print axioms QCertBench.DENSITY.states
#print axioms QCertBench.DENSITY.evolution
#print axioms QCertBench.DENSITY.born
#print axioms QCertBench.DENSITY.partialTrace
#print axioms QCertBench.DENSITY.subsystem
#print axioms QCertBench.DENSITY.purification
#print axioms QCertBench.DENSITY.isDensity_maxMixed
#print axioms QCertBench.DENSITY.isDensity_kron
#print axioms QCertBench.DENSITY.maxEnt_isPurification
#print axioms QCertBench.DENSITY.norm_maxEnt
#print axioms QCertBench.DENSITY.rank_maxMixed
#print axioms QCertBench.DENSITY.not_exists_isPurification_one
#print axioms QCertBench.DENSITY.trB_kron_outer
#print axioms QCertBench.DENSITY.maxEnt_eq_sum
