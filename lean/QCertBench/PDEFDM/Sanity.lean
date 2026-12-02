import QCertBench.PDEFDM.Statement

/-!
# PDEFDM: sanity checks

* `coeff_k1`, `coeff_k2`: the coefficients (3.4) give the standard stencils: for `k = 1`,
  `r_1 = 1`, `r_0 = −2` (`L = S − 2I + S^{−1}`); for `k = 2`, `r_1 = 4/3`, `r_2 = −1/12`,
  `r_0 = −5/2`.
* `kcond_exists`: Lemma 2's hypothesis `k < (6/π²)^{1/3} n^{2/3}` holds for every `k ≥ 1` with
  `n = 2k²`, so the third part of `Lambda1` is not vacuous for any `k`. The other claims have only
  the hypotheses `n ≥ 1`, `k ≥ 1`, `1 ≤ j ≤ k`.
-/

namespace QCertBench.PDEFDM.Sanity

open Finset

theorem coeff_k1 : coeff 1 1 = 1 ∧ coeff0 1 = -2 := by
  refine ⟨?_, ?_⟩
  · norm_num [coeff, Nat.factorial]
  · norm_num [coeff0, coeff, Nat.factorial]

theorem coeff_k2 : coeff 2 1 = 4 / 3 ∧ coeff 2 2 = -1 / 12 ∧ coeff0 2 = -5 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [coeff, Nat.factorial]
  · norm_num [coeff, Nat.factorial]
  · rw [coeff0, show Icc 1 2 = {1, 2} from rfl, sum_pair (by norm_num)]
    norm_num [coeff, Nat.factorial]

/-- Lemma 2's condition `k < (6/π²)^{1/3} n^{2/3}` holds for `n = 2k²`. -/
theorem kcond_exists (k : ℕ) (hk : 1 ≤ k) :
    ∃ n : ℕ, 1 ≤ n ∧
      (k : ℝ) < (6 / Real.pi ^ 2) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  refine ⟨2 * k ^ 2, by nlinarith, ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have hpi16 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  have hn : ((2 * k ^ 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = ((4 * (k : ℝ) ^ 4)) ^ ((1 : ℝ) / 3) := by
    rw [show (2 : ℝ) / 3 = 2 * (1 / 3) by norm_num, Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [hn, ← Real.mul_rpow (by positivity) (by positivity)]
  have hcube : (k : ℝ) = ((k : ℝ) ^ 3) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
    norm_num
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h3 : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
  have key : (k : ℝ) ^ 3 < 6 / Real.pi ^ 2 * (4 * (k : ℝ) ^ 4) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hpi]
    have h4 : (k : ℝ) ^ 4 = (k : ℝ) ^ 3 * k := by ring
    rw [h4]
    nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, mul_le_mul_of_nonneg_left hpi16 h3.le]
  calc (k : ℝ) = ((k : ℝ) ^ 3) ^ ((1 : ℝ) / 3) := hcube
    _ < (6 / Real.pi ^ 2 * (4 * (k : ℝ) ^ 4)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_lt_rpow (by positivity) key (by norm_num)

end QCertBench.PDEFDM.Sanity
