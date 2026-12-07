import QAlgLib.FIDELITY.Main
import QAlgLib.FIDELITY.Sanity

/-!
# FIDELITY: axiom audit

Prints the axioms of the main theorem and of its five parts, and of the checks in `Sanity.lean`.
Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.FIDELITY.statement
#print axioms QAlgLib.FIDELITY.forms_claim
#print axioms QAlgLib.FIDELITY.symmetric_claim
#print axioms QAlgLib.FIDELITY.bounds_claim
#print axioms QAlgLib.FIDELITY.pureStates_claim
#print axioms QAlgLib.FIDELITY.invariance_claim
#print axioms QAlgLib.FIDELITY.exists_unit
#print axioms QAlgLib.FIDELITY.hyps_density
#print axioms QAlgLib.FIDELITY.hyps_unitary
#print axioms QAlgLib.FIDELITY.hyps_isometry
#print axioms QAlgLib.FIDELITY.hyps_isometry_of_card_le
#print axioms QAlgLib.FIDELITY.sqrt_posSemidef
#print axioms QAlgLib.FIDELITY.fidelity_sq_ketbra
#print axioms QAlgLib.FIDELITY.traceDist_eq_sqrt_one_sub_fidelity_sq
#print axioms QAlgLib.FIDELITY.fidelity_single_ne
#print axioms QAlgLib.FIDELITY.isDensity_sigmaEx
#print axioms QAlgLib.FIDELITY.noncomm_ne
#print axioms QAlgLib.FIDELITY.fidelity_noncomm
#print axioms QAlgLib.FIDELITY.singular_noncomm
#print axioms QAlgLib.FIDELITY.fidelity_diagonal
#print axioms QAlgLib.FIDELITY.isDensity_maxMixed
#print axioms QAlgLib.FIDELITY.fidelity_maxMixed_self
#print axioms QAlgLib.FIDELITY.fidelity_maxMixed_ketbra
#print axioms QAlgLib.FIDELITY.fidelity_dim_one
#print axioms QAlgLib.FIDELITY.not_isDensity_empty
#print axioms QAlgLib.FIDELITY.fidelity_empty
#print axioms QAlgLib.FIDELITY.fidelity_zero_plus
