import QCertBench.ADVPOS.Main
import QCertBench.ADVPOS.Sanity

/-!
# ADVPOS: axiom audit

Prints the axioms of the main theorem, of its parts, of the route lemmas later items can reuse, and
of the checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md rule 2).
-/

#print axioms QCertBench.ADVPOS.statement
#print axioms QCertBench.ADVPOS.finalOverlap_claim
#print axioms QCertBench.ADVPOS.lemma1_claim
#print axioms QCertBench.ADVPOS.progressStart_claim
#print axioms QCertBench.ADVPOS.progressDrop_claim
#print axioms QCertBench.ADVPOS.progressStep_claim
#print axioms QCertBench.ADVPOS.progressStepMax_claim
#print axioms QCertBench.ADVPOS.lmaxLe_claim
#print axioms QCertBench.ADVPOS.theorem2_claim
#print axioms QCertBench.ADVPOS.theorem6_claim
#print axioms QCertBench.ADVPOS.overlap_le
#print axioms QCertBench.ADVPOS.rho_final_le
#print axioms QCertBench.ADVPOS.progress_step_block
#print axioms QCertBench.ADVPOS.progress_drop
#print axioms QCertBench.ADVPOS.bound_of_step
#print axioms QCertBench.ADVPOS.one_letter_bit
#print axioms QCertBench.ADVPOS.one_letter_xor
#print axioms QCertBench.ADVPOS.or_relation
#print axioms QCertBench.ADVPOS.pos_of_pos
#print axioms QCertBench.ADVPOS.empty_relation
#print axioms QCertBench.ADVPOS.rho_eq_reducedInput
#print axioms QCertBench.ADVPOS.rightmostBit
#print axioms QCertBench.ADVPOS.bitQuery_eq_hadamard_phase_hadamard
#print axioms QCertBench.ADVPOS.readOnePhase_computes
#print axioms QCertBench.ADVPOS.scan_computes
#print axioms QCertBench.ADVPOS.or_lower_bound
#print axioms QCertBench.ADVPOS.printed_item1_false
#print axioms QCertBench.ADVPOS.bitOracle_eq_bitQuery
