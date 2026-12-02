import QCertBench.ADVGEN.Main
import QCertBench.ADVGEN.Sanity

/-!
# ADVGEN: axiom audit

Prints the axioms of the main theorem, of its parts, of the route lemmas later items can reuse, and
of the checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md rule 2).
-/

#print axioms QCertBench.ADVGEN.statement
#print axioms QCertBench.ADVGEN.topEigenvector_claim
#print axioms QCertBench.ADVGEN.progressStart_claim
#print axioms QCertBench.ADVGEN.progressStep_claim
#print axioms QCertBench.ADVGEN.progressEnd_claim
#print axioms QCertBench.ADVGEN.progressEndBoolean_claim
#print axioms QCertBench.ADVGEN.pointwiseBound_claim
#print axioms QCertBench.ADVGEN.pointwiseBoundBoolean_claim
#print axioms QCertBench.ADVGEN.denominatorPos_claim
#print axioms QCertBench.ADVGEN.advIsMax_claim
#print axioms QCertBench.ADVGEN.theorem2_claim
#print axioms QCertBench.ADVGEN.advLeAdvPM_claim
#print axioms QCertBench.ADVGEN.norm_pairing_le
#print axioms QCertBench.ADVGEN.progress_step_block
#print axioms QCertBench.ADVGEN.progress_final_le
#print axioms QCertBench.ADVGEN.rootPhaseQuery_two
#print axioms QCertBench.ADVGEN.one_letter
#print axioms QCertBench.ADVGEN.one_bit_phase
#print axioms QCertBench.ADVGEN.one_letter_bound
#print axioms QCertBench.ADVGEN.advPM_one_letter
#print axioms QCertBench.ADVGEN.boolean_false_at_one
#print axioms QCertBench.ADVGEN.advGenConstant_pos_iff
#print axioms QCertBench.ADVGEN.reducedInput_eq_sum
#print axioms QCertBench.ADVGEN.hsInner_im_eq_zero
#print axioms QCertBench.ADVGEN.starGamma_neg
#print axioms QCertBench.ADVGEN.starGamma_pos
#print axioms QCertBench.ADVGEN.sqrt_le_advPM
#print axioms QCertBench.ADVGEN.or_bound
#print axioms QCertBench.ADVGEN.scan_computesOn
