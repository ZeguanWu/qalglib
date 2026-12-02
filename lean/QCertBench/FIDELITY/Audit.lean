import QCertBench.FIDELITY.Main
import QCertBench.FIDELITY.Sanity

/-!
# FIDELITY: axiom audit

Prints the axioms of the main theorem and of its five parts, and of the checks in `Sanity.lean`.
Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.FIDELITY.statement
#print axioms QCertBench.FIDELITY.forms_claim
#print axioms QCertBench.FIDELITY.symmetric_claim
#print axioms QCertBench.FIDELITY.bounds_claim
#print axioms QCertBench.FIDELITY.pureStates_claim
#print axioms QCertBench.FIDELITY.invariance_claim
#print axioms QCertBench.FIDELITY.exists_unit
#print axioms QCertBench.FIDELITY.hyps_density
#print axioms QCertBench.FIDELITY.hyps_unitary
#print axioms QCertBench.FIDELITY.hyps_isometry
#print axioms QCertBench.FIDELITY.hyps_isometry_of_card_le
#print axioms QCertBench.FIDELITY.sqrt_posSemidef
#print axioms QCertBench.FIDELITY.fidelity_sq_ketbra
#print axioms QCertBench.FIDELITY.traceDist_eq_sqrt_one_sub_fidelity_sq
#print axioms QCertBench.FIDELITY.fidelity_single_ne
#print axioms QCertBench.FIDELITY.isDensity_sigmaEx
#print axioms QCertBench.FIDELITY.noncomm_ne
#print axioms QCertBench.FIDELITY.fidelity_noncomm
#print axioms QCertBench.FIDELITY.singular_noncomm
#print axioms QCertBench.FIDELITY.fidelity_diagonal
#print axioms QCertBench.FIDELITY.isDensity_maxMixed
#print axioms QCertBench.FIDELITY.fidelity_maxMixed_self
#print axioms QCertBench.FIDELITY.fidelity_maxMixed_ketbra
#print axioms QCertBench.FIDELITY.fidelity_dim_one
#print axioms QCertBench.FIDELITY.not_isDensity_empty
#print axioms QCertBench.FIDELITY.fidelity_empty
#print axioms QCertBench.FIDELITY.fidelity_zero_plus
