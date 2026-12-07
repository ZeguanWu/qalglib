import QAlgLib.ADVGEN.Main
import QAlgLib.ADVGEN.Sanity

/-!
# ADVGEN: axiom audit

Prints the axioms of the main theorem, of its parts, of the route lemmas later items can reuse, and
of the checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md rule 2).
-/

#print axioms QAlgLib.ADVGEN.statement
#print axioms QAlgLib.ADVGEN.topEigenvector_claim
#print axioms QAlgLib.ADVGEN.progressStart_claim
#print axioms QAlgLib.ADVGEN.progressStep_claim
#print axioms QAlgLib.ADVGEN.progressEnd_claim
#print axioms QAlgLib.ADVGEN.progressEndBoolean_claim
#print axioms QAlgLib.ADVGEN.pointwiseBound_claim
#print axioms QAlgLib.ADVGEN.pointwiseBoundBoolean_claim
#print axioms QAlgLib.ADVGEN.denominatorPos_claim
#print axioms QAlgLib.ADVGEN.advIsMax_claim
#print axioms QAlgLib.ADVGEN.theorem2_claim
#print axioms QAlgLib.ADVGEN.advLeAdvPM_claim
#print axioms QAlgLib.ADVGEN.norm_pairing_le
#print axioms QAlgLib.ADVGEN.progress_step_block
#print axioms QAlgLib.ADVGEN.progress_final_le
#print axioms QAlgLib.ADVGEN.rootPhaseQuery_two
#print axioms QAlgLib.ADVGEN.one_letter
#print axioms QAlgLib.ADVGEN.one_bit_phase
#print axioms QAlgLib.ADVGEN.one_letter_bound
#print axioms QAlgLib.ADVGEN.advPM_one_letter
#print axioms QAlgLib.ADVGEN.boolean_false_at_one
#print axioms QAlgLib.ADVGEN.advGenConstant_pos_iff
#print axioms QAlgLib.ADVGEN.reducedInput_eq_sum
#print axioms QAlgLib.ADVGEN.hsInner_im_eq_zero
#print axioms QAlgLib.ADVGEN.starGamma_neg
#print axioms QAlgLib.ADVGEN.starGamma_pos
#print axioms QAlgLib.ADVGEN.sqrt_le_advPM
#print axioms QAlgLib.ADVGEN.or_bound
#print axioms QAlgLib.ADVGEN.scan_computesOn
