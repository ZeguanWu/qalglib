import QCertBench.FOURIERLOW.Main
import QCertBench.FOURIERLOW.Sanity

/-!
# FOURIERLOW: axiom audit

Prints the axioms the main theorem depends on, then those of the proof's main steps, and of the sanity
checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.FOURIERLOW.statement

#print axioms QCertBench.FOURIERLOW.cos_pi_mul_half_le
#print axioms QCertBench.FOURIERLOW.abs_sin_le
#print axioms QCertBench.FOURIERLOW.hasSum_w
#print axioms QCertBench.FOURIERLOW.hasSum_arcsin
#print axioms QCertBench.FOURIERLOW.hasSum_b1
#print axioms QCertBench.FOURIERLOW.hasSum_bPow
#print axioms QCertBench.FOURIERLOW.bPow_sum_le
#print axioms QCertBench.FOURIERLOW.tail_le
#print axioms QCertBench.FOURIERLOW.tailMass_le
#print axioms QCertBench.FOURIERLOW.sin_pow_eq
#print axioms QCertBench.FOURIERLOW.norm_sin_pow_sub_trunc_le
#print axioms QCertBench.FOURIERLOW.rep_sinTrunc
#print axioms QCertBench.FOURIERLOW.rep_approx
#print axioms QCertBench.FOURIERLOW.small_case
#print axioms QCertBench.FOURIERLOW.large_case_numbers

#print axioms QCertBench.FOURIERLOW.degree_cast
#print axioms QCertBench.FOURIERLOW.card_index
#print axioms QCertBench.FOURIERLOW.degree_zero
#print axioms QCertBench.FOURIERLOW.degree_eq_zero_of_le
#print axioms QCertBench.FOURIERLOW.two_le_degree
#print axioms QCertBench.FOURIERLOW.hypothesis_holds
#print axioms QCertBench.FOURIERLOW.weight_lower_bound
#print axioms QCertBench.FOURIERLOW.no_constant_approx
#print axioms QCertBench.FOURIERLOW.degree_linear_pos
#print axioms QCertBench.FOURIERLOW.band_iff
#print axioms QCertBench.FOURIERLOW.linear_instance
#print axioms QCertBench.FOURIERLOW.degree_depends_only_on_weight
