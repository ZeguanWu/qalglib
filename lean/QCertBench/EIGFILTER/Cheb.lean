import QCertBench.EIGFILTER.Statement

/-!
# EIGFILTER: Chebyshev polynomials outside `[−1, 1]`, and Lemma 13

For `y ≥ 1`, with `z = y + √(y² − 1)` and `θ = log z`, `y = cosh θ = ½(z + z⁻¹)` and
`T_ℓ(y) = cosh(ℓθ) = ½(z^ℓ + z^{−ℓ})` (Mathlib's `Chebyshev.T_real_cosh`), the representation in the proof of
LT20 Lemma 13. From it:
* `one_le_T`, `T_mono`: `T_ℓ ≥ 1` and `T_ℓ` is increasing on `[1, ∞)` ("the monotonicity of Chebyshev
  polynomials outside of `[−1, 1]`", App. E);
* `abs_T_le`: `|T_ℓ(y)| ≤ T_ℓ(c)` for `|y| ≤ c`, `c ≥ 1`;
* `lemma13`: `T_ℓ(1 + δ) ≥ ½e^{ℓ√δ}` for `0 ≤ δ ≤ 3 − 2√2`. The source bounds `log z ≥ √(2δ) − δ` through
  `z ≥ 1 + √(2δ)` and `log(1 + u) ≥ u − u²/2`; here `log z ≥ 1 − z⁻¹ = √(2δ + δ²) − δ`, which is
  `≥ √δ` for `δ ≤ 1/4`, a range that contains `[0, 3 − 2√2]`.
-/

namespace QCertBench.EIGFILTER

open Polynomial

noncomputable section

/-- `θ(y) = log(y + √(y² − 1))`, the inverse of `cosh` on `[1, ∞)`. -/
def acoshL (y : ℝ) : ℝ :=
  Real.log (y + √(y ^ 2 - 1))

theorem arg_pos {y : ℝ} (hy : 1 ≤ y) : 0 < y + √(y ^ 2 - 1) := by
  have := Real.sqrt_nonneg (y ^ 2 - 1)
  linarith

theorem arg_inv {y : ℝ} (hy : 1 ≤ y) : (y + √(y ^ 2 - 1))⁻¹ = y - √(y ^ 2 - 1) := by
  have hr : √(y ^ 2 - 1) ^ 2 = y ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  refine inv_eq_of_mul_eq_one_right ?_
  linear_combination (-1 : ℝ) * hr

theorem cosh_acoshL {y : ℝ} (hy : 1 ≤ y) : Real.cosh (acoshL y) = y := by
  rw [acoshL, Real.cosh_log (arg_pos hy), arg_inv hy]
  ring

theorem acoshL_nonneg {y : ℝ} (hy : 1 ≤ y) : 0 ≤ acoshL y := by
  refine Real.log_nonneg ?_
  have := Real.sqrt_nonneg (y ^ 2 - 1)
  linarith

theorem acoshL_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : acoshL a ≤ acoshL b := by
  refine Real.log_le_log (arg_pos ha) (add_le_add hab (Real.sqrt_le_sqrt ?_))
  nlinarith

/-- `T_ℓ(y) = cosh(ℓθ(y))` for `y ≥ 1`. -/
theorem T_eval_of_one_le (ℓ : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    (Chebyshev.T ℝ ℓ).eval y = Real.cosh (ℓ * acoshL y) := by
  conv_lhs => rw [← cosh_acoshL hy]
  rw [Chebyshev.T_real_cosh]
  simp

theorem one_le_T (ℓ : ℕ) {y : ℝ} (hy : 1 ≤ y) : 1 ≤ (Chebyshev.T ℝ ℓ).eval y := by
  rw [T_eval_of_one_le ℓ hy]
  exact Real.one_le_cosh _

theorem T_mono (ℓ : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (Chebyshev.T ℝ ℓ).eval a ≤ (Chebyshev.T ℝ ℓ).eval b := by
  rw [T_eval_of_one_le ℓ ha, T_eval_of_one_le ℓ (ha.trans hab), Real.cosh_le_cosh,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg ℓ) (acoshL_nonneg ha)),
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg ℓ) (acoshL_nonneg (ha.trans hab)))]
  exact mul_le_mul_of_nonneg_left (acoshL_mono ha hab) (Nat.cast_nonneg ℓ)

/-- `|T_ℓ(−x)| = |T_ℓ(x)|`. -/
theorem abs_T_neg (ℓ : ℕ) (x : ℝ) :
    |(Chebyshev.T ℝ ℓ).eval (-x)| = |(Chebyshev.T ℝ ℓ).eval x| := by
  rw [Chebyshev.T_eval_neg, abs_mul, ← Int.cast_abs, Int.abs_negOnePow, Int.cast_one, one_mul]

/-- `|T_ℓ(y)| ≤ T_ℓ(c)` for `|y| ≤ c` and `c ≥ 1`. -/
theorem abs_T_le (ℓ : ℕ) {c y : ℝ} (hc : 1 ≤ c) (hy : |y| ≤ c) :
    |(Chebyshev.T ℝ ℓ).eval y| ≤ (Chebyshev.T ℝ ℓ).eval c := by
  by_cases h1 : |y| ≤ 1
  · exact (Chebyshev.abs_eval_T_real_le_one _ h1).trans (one_le_T ℓ hc)
  · replace h1 := not_le.1 h1
    have habs : |(Chebyshev.T ℝ ℓ).eval y| = (Chebyshev.T ℝ ℓ).eval |y| := by
      have hpos := one_le_T ℓ h1.le
      rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hpos ⊢
        exact abs_of_nonneg (by linarith)
      · have e : y = -|y| := by rw [abs_of_neg hy0]; ring
        rw [e, abs_T_neg, abs_neg, abs_abs, abs_of_nonneg (by linarith)]
    rw [habs]
    exact T_mono ℓ h1.le hy

/-- `T_ℓ(c) ≠ 0` and `|T_ℓ(−c)| = T_ℓ(c)` for `c ≥ 1`. -/
theorem abs_T_neg_of_one_le (ℓ : ℕ) {c : ℝ} (hc : 1 ≤ c) :
    |(Chebyshev.T ℝ ℓ).eval (-c)| = (Chebyshev.T ℝ ℓ).eval c := by
  rw [abs_T_neg, abs_of_nonneg (by linarith [one_le_T ℓ hc])]

/-- **LT20 Lemma 13.** -/
theorem lemma13 : Lemma13 := by
  intro ℓ δ hδ0 hδ1
  have hy : (1 : ℝ) ≤ 1 + δ := by linarith
  have h118 : (11 / 8 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h14 : δ ≤ 1 / 4 := by linarith
  have hs : √δ ^ 2 = δ := Real.sq_sqrt hδ0
  have hsn := Real.sqrt_nonneg δ
  have hhalf : √δ ≤ 1 / 2 := by nlinarith
  have hkey : (√δ + δ) ^ 2 ≤ (1 + δ) ^ 2 - 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hhalf hδ0]
  have hr : √δ + δ ≤ √((1 + δ) ^ 2 - 1) :=
    (Real.le_sqrt (by positivity) (by nlinarith)).2 hkey
  have hθ : √δ ≤ acoshL (1 + δ) := by
    have hlog := Real.one_sub_inv_le_log_of_pos (arg_pos hy)
    rw [arg_inv hy] at hlog
    rw [acoshL]
    linarith
  rw [T_eval_of_one_le ℓ hy, Real.cosh_eq]
  have he := Real.exp_pos (-(ℓ * acoshL (1 + δ)))
  have hmono : Real.exp (ℓ * √δ) ≤ Real.exp (ℓ * acoshL (1 + δ)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg ℓ))
  linarith

end

end QCertBench.EIGFILTER
