import QAlgLib.ADVPOS.Main
import QAlgLib.ADVPOS.Sanity

/-!
# ADVPOS: axiom audit

Prints the axioms of the main theorem, of its parts, of the route lemmas later items can reuse, and
of the checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md rule 2).
-/

#print axioms QAlgLib.ADVPOS.statement
#print axioms QAlgLib.ADVPOS.finalOverlap_claim
#print axioms QAlgLib.ADVPOS.lemma1_claim
#print axioms QAlgLib.ADVPOS.progressStart_claim
#print axioms QAlgLib.ADVPOS.progressDrop_claim
#print axioms QAlgLib.ADVPOS.progressStep_claim
#print axioms QAlgLib.ADVPOS.progressStepMax_claim
#print axioms QAlgLib.ADVPOS.lmaxLe_claim
#print axioms QAlgLib.ADVPOS.theorem2_claim
#print axioms QAlgLib.ADVPOS.theorem6_claim
#print axioms QAlgLib.ADVPOS.overlap_le
#print axioms QAlgLib.ADVPOS.rho_final_le
#print axioms QAlgLib.ADVPOS.progress_step_block
#print axioms QAlgLib.ADVPOS.progress_drop
#print axioms QAlgLib.ADVPOS.bound_of_step
#print axioms QAlgLib.ADVPOS.one_letter_bit
#print axioms QAlgLib.ADVPOS.one_letter_xor
#print axioms QAlgLib.ADVPOS.or_relation
#print axioms QAlgLib.ADVPOS.pos_of_pos
#print axioms QAlgLib.ADVPOS.empty_relation
#print axioms QAlgLib.ADVPOS.rho_eq_reducedInput
#print axioms QAlgLib.ADVPOS.rightmostBit
#print axioms QAlgLib.ADVPOS.bitQuery_eq_hadamard_phase_hadamard
#print axioms QAlgLib.ADVPOS.readOnePhase_computes
#print axioms QAlgLib.ADVPOS.scan_computes
#print axioms QAlgLib.ADVPOS.or_lower_bound
#print axioms QAlgLib.ADVPOS.printed_item1_false
#print axioms QAlgLib.ADVPOS.bitOracle_eq_bitQuery
