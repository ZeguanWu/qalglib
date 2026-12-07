import QAlgLib.FOURIERLOW.Main
import QAlgLib.FOURIERLOW.Sanity

/-!
# FOURIERLOW: axiom audit

Prints the axioms the main theorem depends on, then those of the proof's main steps, and of the sanity
checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.FOURIERLOW.statement

#print axioms QAlgLib.FOURIERLOW.cos_pi_mul_half_le
#print axioms QAlgLib.FOURIERLOW.abs_sin_le
#print axioms QAlgLib.FOURIERLOW.hasSum_w
#print axioms QAlgLib.FOURIERLOW.hasSum_arcsin
#print axioms QAlgLib.FOURIERLOW.hasSum_b1
#print axioms QAlgLib.FOURIERLOW.hasSum_bPow
#print axioms QAlgLib.FOURIERLOW.bPow_sum_le
#print axioms QAlgLib.FOURIERLOW.tail_le
#print axioms QAlgLib.FOURIERLOW.tailMass_le
#print axioms QAlgLib.FOURIERLOW.sin_pow_eq
#print axioms QAlgLib.FOURIERLOW.norm_sin_pow_sub_trunc_le
#print axioms QAlgLib.FOURIERLOW.rep_sinTrunc
#print axioms QAlgLib.FOURIERLOW.rep_approx
#print axioms QAlgLib.FOURIERLOW.small_case
#print axioms QAlgLib.FOURIERLOW.large_case_numbers

#print axioms QAlgLib.FOURIERLOW.degree_cast
#print axioms QAlgLib.FOURIERLOW.card_index
#print axioms QAlgLib.FOURIERLOW.degree_zero
#print axioms QAlgLib.FOURIERLOW.degree_eq_zero_of_le
#print axioms QAlgLib.FOURIERLOW.two_le_degree
#print axioms QAlgLib.FOURIERLOW.hypothesis_holds
#print axioms QAlgLib.FOURIERLOW.weight_lower_bound
#print axioms QAlgLib.FOURIERLOW.no_constant_approx
#print axioms QAlgLib.FOURIERLOW.degree_linear_pos
#print axioms QAlgLib.FOURIERLOW.band_iff
#print axioms QAlgLib.FOURIERLOW.linear_instance
#print axioms QAlgLib.FOURIERLOW.degree_depends_only_on_weight
