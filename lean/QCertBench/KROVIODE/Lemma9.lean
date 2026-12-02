import QCertBench.KROVIODE.Series

/-!
# KROVIODE: Kro22 Lemmas 7 and 9 and Remark 5

With `u = T_k(Ah) exp(−Ah)` (the ratio `l₀′l₀⁻¹` of one truncated step to one exact step):
* `‖I − u‖ ≤ e²/(k+1)!` for `‖Ah‖ ≤ 1` (Lemma 7, through Lemma 12 and `‖exp(−Ah)‖ ≤ e`);
* `‖I − uʲ‖ ≤ (1 + e²/(k+1)!)ʲ − 1 ≤ (e − 1)je²/(k+1)!` when `je²/(k+1)! ≤ 1` (Lemma 9's (5.19)–(5.27), with
  `(1+x)ʲ ≤ e^{jx}` and the chord `e^y − 1 ≤ (e − 1)y` on `[0, 1]` in place of the binomial sum);
* `(L₀ − L₀′)L₀⁻¹ = I − u^m` (5.19), so Lemma 9; and Remark 5 for every `j ≤ m`.
-/

namespace QCertBench.KROVIODE

open Matrix QCertBench.ODETAYLORLS
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

variable {N : ℕ}

/-- The ratio `u = T_k(M) exp(−M)` of one truncated step to one exact step (`M = Ah`). -/
def uMat (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  tayT k M * NormedSpace.exp (-M)

lemma exp_mul_exp_neg' (M : Matrix (Fin N) (Fin N) ℂ) :
    NormedSpace.exp M * NormedSpace.exp (-M) = 1 := by
  rw [← Matrix.exp_add_of_commute M (-M) (Commute.neg_right (Commute.refl M)), add_neg_cancel,
    NormedSpace.exp_zero]

lemma exp_neg_mul_exp' (M : Matrix (Fin N) (Fin N) ℂ) :
    NormedSpace.exp (-M) * NormedSpace.exp M = 1 := by
  rw [← Matrix.exp_add_of_commute (-M) M (Commute.neg_left (Commute.refl M)), neg_add_cancel,
    NormedSpace.exp_zero]

lemma commute_tayT_exp (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) :
    Commute (tayT k M) (NormedSpace.exp (c • M)) :=
  ((commute_tayT k M).symm.smul_right c).exp_right

/-- `I − u = (exp M − T_k(M)) exp(−M)`. -/
lemma one_sub_uMat (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    1 - uMat k M = (NormedSpace.exp M - tayT k M) * NormedSpace.exp (-M) := by
  rw [uMat, Matrix.sub_mul, exp_mul_exp_neg']

lemma exp_two_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
  rw [← Real.exp_add]
  norm_num

/-- **Kro22 Lemma 7**: `‖I − u‖ ≤ e²/(k+1)!` for `‖M‖ ≤ 1`. -/
lemma norm_one_sub_uMat_le {M : Matrix (Fin N) (Fin N) ℂ} (hM : ‖M‖ ≤ 1) (k : ℕ) :
    ‖1 - uMat k M‖ ≤ Real.exp 2 / (k + 1)! := by
  rw [one_sub_uMat]
  have h1 := norm_exp_sub_tayT_le hM k
  have h2 : ‖NormedSpace.exp (-M)‖ ≤ Real.exp 1 := norm_exp_le_e (by rwa [norm_neg])
  calc ‖(NormedSpace.exp M - tayT k M) * NormedSpace.exp (-M)‖
      ≤ ‖NormedSpace.exp M - tayT k M‖ * ‖NormedSpace.exp (-M)‖ := norm_mul_le _ _
    _ ≤ Real.exp 1 / (k + 1)! * Real.exp 1 := by gcongr
    _ = Real.exp 2 / (k + 1)! := by rw [exp_two_eq]; ring

lemma norm_uMat_le {M : Matrix (Fin N) (Fin N) ℂ} (hM : ‖M‖ ≤ 1) (k : ℕ) :
    ‖uMat k M‖ ≤ 1 + Real.exp 2 / (k + 1)! := by
  have h := norm_one_sub_uMat_le hM k
  have e : uMat k M = 1 - (1 - uMat k M) := by abel
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add norm_one_le' h)

/-- `‖Σ_{i<j} uⁱ‖ ≤ Σ_{i<j} (1 + x)ⁱ` with `x = e²/(k+1)!`. -/
lemma norm_geom_uMat_le {M : Matrix (Fin N) (Fin N) ℂ} (hM : ‖M‖ ≤ 1) (k j : ℕ) :
    ‖∑ i ∈ Finset.range j, uMat k M ^ i‖ ≤
      ∑ i ∈ Finset.range j, (1 + Real.exp 2 / (k + 1)!) ^ i := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (norm_pow_le_pow _ i).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_uMat_le hM k) i)

/-- `‖I − uʲ‖ ≤ (1 + x)ʲ − 1` with `x = e²/(k+1)!`. -/
lemma norm_one_sub_uMat_pow_le {M : Matrix (Fin N) (Fin N) ℂ} (hM : ‖M‖ ≤ 1) (k j : ℕ) :
    ‖1 - uMat k M ^ j‖ ≤ (1 + Real.exp 2 / (k + 1)!) ^ j - 1 := by
  set x := Real.exp 2 / (k + 1)! with hx
  have hx0 : 0 ≤ x := by positivity
  have e : 1 - uMat k M ^ j = (∑ i ∈ Finset.range j, uMat k M ^ i) * (1 - uMat k M) := by
    have := geom_sum_mul (uMat k M) j
    rw [← neg_sub, ← this, ← mul_neg, neg_sub]
  rw [e]
  have hg : (∑ i ∈ Finset.range j, (1 + x) ^ i) * x = (1 + x) ^ j - 1 := by
    have := geom_sum_mul (1 + x) j
    rwa [add_sub_cancel_left] at this
  calc ‖(∑ i ∈ Finset.range j, uMat k M ^ i) * (1 - uMat k M)‖
      ≤ ‖∑ i ∈ Finset.range j, uMat k M ^ i‖ * ‖1 - uMat k M‖ := norm_mul_le _ _
    _ ≤ (∑ i ∈ Finset.range j, (1 + x) ^ i) * x := by
        gcongr
        · exact norm_geom_uMat_le hM k j
        · exact norm_one_sub_uMat_le hM k
    _ = (1 + x) ^ j - 1 := hg

/-- `e^y − 1 ≤ (e − 1)y` for `0 ≤ y ≤ 1` (the chord of the convex exponential). -/
lemma exp_sub_one_le_chord {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : Real.exp y - 1 ≤ (Real.exp 1 - 1) * y := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1) (sub_nonneg.2 hy1) hy0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at h
  linarith

/-- `(1 + x)ʲ − 1 ≤ (e − 1)jx` when `jx ≤ 1`, `x ≥ 0`. -/
lemma one_add_pow_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) {j : ℕ} (hjx : j * x ≤ 1) :
    (1 + x) ^ j - 1 ≤ (Real.exp 1 - 1) * (j * x) := by
  have h1 : (1 + x) ^ j ≤ Real.exp (j * x) := by
    calc (1 + x) ^ j ≤ Real.exp x ^ j := by
          gcongr
          linarith [Real.add_one_le_exp x]
      _ = Real.exp (j * x) := by rw [← Real.exp_nat_mul]
  have h2 := exp_sub_one_le_chord (by positivity : (0 : ℝ) ≤ j * x) hjx
  linarith

/-- **Kro22 Remark 5** (and Lemma 9 at `j = m`): `‖I − uʲ‖ ≤ (e − 1)je²/(k+1)!` when `je²/(k+1)! ≤ 1`. -/
lemma norm_one_sub_uMat_pow_le' {M : Matrix (Fin N) (Fin N) ℂ} (hM : ‖M‖ ≤ 1) (k j : ℕ)
    (hj : j * Real.exp 2 / (k + 1)! ≤ 1) :
    ‖1 - uMat k M ^ j‖ ≤ (Real.exp 1 - 1) * j * Real.exp 2 / (k + 1)! := by
  have hx0 : (0 : ℝ) ≤ Real.exp 2 / (k + 1)! := by positivity
  have hjx : (j : ℝ) * (Real.exp 2 / (k + 1)!) ≤ 1 := by rwa [mul_div_assoc']
  refine (norm_one_sub_uMat_pow_le hM k j).trans ((one_add_pow_sub_one_le hx0 hjx).trans (le_of_eq ?_))
  ring

/-- `exp(−(mh)A) = exp(−hA)^m`. -/
lemma exp_neg_mul_eq_pow (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m : ℕ) :
    NormedSpace.exp (-(((m * h : ℝ) : ℂ) • A)) = NormedSpace.exp (-((h : ℂ) • A)) ^ m := by
  rw [← Matrix.exp_nsmul]
  congr 1
  rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 2
  push_cast
  ring

/-- `(L₀ − L₀′)L₀⁻¹ = I − u^m` (Eq. (5.19)). -/
lemma lemma9_eq (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m k : ℕ) :
    (NormedSpace.exp (((m * h : ℝ) : ℂ) • A) - tayT k ((h : ℂ) • A) ^ m) *
        NormedSpace.exp (-(((m * h : ℝ) : ℂ) • A)) = 1 - uMat k ((h : ℂ) • A) ^ m := by
  have hc : Commute (tayT k ((h : ℂ) • A)) (NormedSpace.exp (-((h : ℂ) • A))) :=
    (commute_tayT k ((h : ℂ) • A)).symm.neg_right.exp_right
  rw [Matrix.sub_mul, exp_mul_exp_neg', exp_neg_mul_eq_pow, uMat, hc.mul_pow]

/-- **Kro22 Lemma 9** (p. 14). -/
theorem lemma9 : Lemma9 := by
  intro N A h m k _ hA hm
  rw [lemma9_eq]
  exact norm_one_sub_uMat_pow_le' hA k m hm

end

end QCertBench.KROVIODE
