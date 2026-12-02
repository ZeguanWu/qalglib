import QCertBench.EIGFILTER.Cheb

/-!
# EIGFILTER: the polynomial `R_ℓ`, its shape, and Lemma 2 (ii), (iii)

With `a(x) = −1 + 2(x² − Δ²)/(1 − Δ²)` (`argPoly`) and `c = (1 + Δ²)/(1 − Δ²)`, `a(0) = −c`, so
`R_ℓ(x) = Q_ℓ(x)/Q_ℓ(0)` with `|Q_ℓ(0)| = T_ℓ(c) ≥ 1`:
* `shape`: `R_ℓ` has degree `2ℓ` and is even (`a = g(x²)` for a linear `g`);
* `Rpoly_eval_zero`: `R_ℓ(0) = 1`;
* `abs_Qpoly_le_one`: `|Q_ℓ| ≤ 1` on `𝒟_Δ`, where `a(x) ∈ [−1, 1]`;
* `lemma2ii`: `T_ℓ(c) ≥ T_ℓ(1 + 2Δ²) ≥ ½e^{√2ℓΔ}` by Lemma 13 at `δ = 2Δ² ≤ 1/6 < 3 − 2√2` (App. E);
* `lemma2iii`: on `|x| ≤ 1`, `a(x) ∈ [−c, 1]`, so `|Q_ℓ(x)| ≤ T_ℓ(c)` (App. E, "monotonicity").
-/

namespace QCertBench.EIGFILTER

open Polynomial

noncomputable section

/-- `c = (1 + Δ²)/(1 − Δ²)`, so that `a(0) = −c`. -/
def cval (Δ : ℝ) : ℝ :=
  (1 + Δ ^ 2) / (1 - Δ ^ 2)

/-- The linear `g` with `a(x) = g(x²)`. -/
def gLin (Δ : ℝ) : ℝ[X] :=
  -1 + C (2 / (1 - Δ ^ 2)) * (X - C (Δ ^ 2))

theorem argPoly_eq_comp (Δ : ℝ) : argPoly Δ = (gLin Δ).comp (X ^ 2) := by
  simp [argPoly, gLin]

theorem argPoly_eval (Δ x : ℝ) : (argPoly Δ).eval x = -1 + 2 / (1 - Δ ^ 2) * (x ^ 2 - Δ ^ 2) := by
  simp [argPoly]

theorem Qpoly_eval (ℓ : ℕ) (Δ x : ℝ) :
    (Qpoly ℓ Δ).eval x = (Chebyshev.T ℝ ℓ).eval (-1 + 2 / (1 - Δ ^ 2) * (x ^ 2 - Δ ^ 2)) := by
  rw [Qpoly, eval_comp, argPoly_eval]

theorem Qpoly_eval_neg (ℓ : ℕ) (Δ x : ℝ) : (Qpoly ℓ Δ).eval (-x) = (Qpoly ℓ Δ).eval x := by
  rw [Qpoly_eval, Qpoly_eval, neg_sq]

theorem Rpoly_eval (ℓ : ℕ) (Δ x : ℝ) :
    (Rpoly ℓ Δ).eval x = ((Chebyshev.T ℝ ℓ).eval (-1 + 2 * (-Δ ^ 2) / (1 - Δ ^ 2)))⁻¹ *
      (Qpoly ℓ Δ).eval x := by
  rw [Rpoly, eval_mul, eval_C]

section Range

variable {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
include hΔ0 hΔ1

theorem one_sub_sq_pos : 0 < 1 - Δ ^ 2 := by nlinarith

theorem denom_arg_eq : -1 + 2 * (-Δ ^ 2) / (1 - Δ ^ 2) = -cval Δ := by
  have := (one_sub_sq_pos hΔ0 hΔ1).ne'
  rw [cval]
  field_simp
  ring

theorem one_add_two_sq_le_cval : 1 + 2 * Δ ^ 2 ≤ cval Δ := by
  have h := one_sub_sq_pos hΔ0 hΔ1
  rw [cval, le_div_iff₀ h]
  nlinarith [sq_nonneg Δ, pow_pos hΔ0 4]

theorem one_le_cval : 1 ≤ cval Δ := by
  have := one_add_two_sq_le_cval hΔ0 hΔ1
  nlinarith [sq_nonneg Δ]

/-- `|Q_ℓ(0)| = T_ℓ(c)`. -/
theorem abs_denom (ℓ : ℕ) :
    |(Chebyshev.T ℝ ℓ).eval (-1 + 2 * (-Δ ^ 2) / (1 - Δ ^ 2))| = (Chebyshev.T ℝ ℓ).eval (cval Δ) := by
  rw [denom_arg_eq hΔ0 hΔ1, abs_T_neg_of_one_le ℓ (one_le_cval hΔ0 hΔ1)]

theorem denom_ne_zero (ℓ : ℕ) : (Chebyshev.T ℝ ℓ).eval (-1 + 2 * (-Δ ^ 2) / (1 - Δ ^ 2)) ≠ 0 := by
  intro h
  have := abs_denom hΔ0 hΔ1 ℓ
  rw [h, abs_zero] at this
  linarith [one_le_T ℓ (one_le_cval hΔ0 hΔ1)]

omit hΔ0 hΔ1 in
theorem Qpoly_eval_zero (ℓ : ℕ) :
    (Qpoly ℓ Δ).eval 0 = (Chebyshev.T ℝ ℓ).eval (-1 + 2 * (-Δ ^ 2) / (1 - Δ ^ 2)) := by
  rw [Qpoly_eval]
  congr 1
  ring

/-- `R_ℓ(0; Δ) = 1`. -/
theorem Rpoly_eval_zero (ℓ : ℕ) : (Rpoly ℓ Δ).eval 0 = 1 := by
  rw [Rpoly_eval, Qpoly_eval_zero, inv_mul_cancel₀ (denom_ne_zero hΔ0 hΔ1 ℓ)]

/-- `|R_ℓ(x)| = |Q_ℓ(x)|/T_ℓ(c)`. -/
theorem abs_Rpoly_eval (ℓ : ℕ) (x : ℝ) :
    |(Rpoly ℓ Δ).eval x| = |(Qpoly ℓ Δ).eval x| / (Chebyshev.T ℝ ℓ).eval (cval Δ) := by
  rw [Rpoly_eval, abs_mul, abs_inv, abs_denom hΔ0 hΔ1, inv_mul_eq_div]

/-- On `𝒟_Δ` the inner argument is in `[−1, 1]`, so `|Q_ℓ| ≤ 1`. -/
theorem abs_Qpoly_le_one (ℓ : ℕ) {x : ℝ} (hx : x ∈ setD Δ) : |(Qpoly ℓ Δ).eval x| ≤ 1 := by
  have h := one_sub_sq_pos hΔ0 hΔ1
  have hx2 : Δ ^ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ 1 := by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> nlinarith
  rw [Qpoly_eval]
  refine Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 ⟨?_, ?_⟩)
  · have : 0 ≤ 2 / (1 - Δ ^ 2) * (x ^ 2 - Δ ^ 2) :=
      mul_nonneg (div_nonneg (by norm_num) h.le) (by linarith)
    linarith
  · have : 2 / (1 - Δ ^ 2) * (x ^ 2 - Δ ^ 2) ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h]
      nlinarith
    linarith

/-- On `|x| ≤ 1` the inner argument is in `[−c, 1]`. -/
theorem abs_arg_le_cval {x : ℝ} (hx : |x| ≤ 1) :
    |-1 + 2 / (1 - Δ ^ 2) * (x ^ 2 - Δ ^ 2)| ≤ cval Δ := by
  have h := one_sub_sq_pos hΔ0 hΔ1
  have hc := one_le_cval hΔ0 hΔ1
  have hx2 : x ^ 2 ≤ 1 := by
    have := abs_le.1 hx
    nlinarith
  have e : -1 + 2 / (1 - Δ ^ 2) * (x ^ 2 - Δ ^ 2) = -cval Δ + 2 / (1 - Δ ^ 2) * x ^ 2 := by
    rw [cval]
    field_simp
    ring
  rw [e, abs_le]
  have h0 : 0 ≤ 2 / (1 - Δ ^ 2) * x ^ 2 := mul_nonneg (div_nonneg (by norm_num) h.le) (sq_nonneg x)
  have h2 : 2 / (1 - Δ ^ 2) * x ^ 2 ≤ 2 / (1 - Δ ^ 2) := by
    calc 2 / (1 - Δ ^ 2) * x ^ 2 ≤ 2 / (1 - Δ ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hx2 (div_nonneg (by norm_num) h.le)
      _ = 2 / (1 - Δ ^ 2) := mul_one _
  have h3 : -cval Δ + 2 / (1 - Δ ^ 2) = 1 := by
    rw [cval]
    field_simp
    ring
  constructor <;> linarith

end Range

/-- **LT20 §3**: `R_ℓ` has degree `2ℓ` and is even, for `0 < Δ < 1`. -/
theorem shape : Shape := by
  intro ℓ Δ hΔ0 hΔ1
  have h := (one_sub_sq_pos hΔ0 hΔ1).ne'
  have hk : (2 / (1 - Δ ^ 2) : ℝ) ≠ 0 := div_ne_zero (by norm_num) h
  have hg : gLin Δ = C (2 / (1 - Δ ^ 2)) * X + C (-1 - 2 / (1 - Δ ^ 2) * Δ ^ 2) := by
    simp only [gLin, map_sub, map_neg, map_one, map_mul]
    ring
  have hgdeg : (gLin Δ).natDegree = 1 := by
    rw [hg, natDegree_add_C, natDegree_C_mul_X _ hk]
  have hQdeg : (Qpoly ℓ Δ).natDegree = 2 * ℓ := by
    rw [Qpoly, natDegree_comp, argPoly_eq_comp, natDegree_comp, hgdeg, natDegree_X_pow,
      Chebyshev.natDegree_T]
    simp only [Int.natAbs_natCast]
    ring
  have hc := inv_ne_zero (denom_ne_zero hΔ0 hΔ1 ℓ)
  refine ⟨?_, ?_⟩
  · rw [Rpoly, natDegree_C_mul hc, hQdeg]
  · intro n hn
    have hQ : Qpoly ℓ Δ = expand ℝ 2 ((Chebyshev.T ℝ ℓ).comp (gLin Δ)) := by
      rw [expand_eq_comp_X_pow, comp_assoc, ← argPoly_eq_comp, Qpoly]
    have h2 : ¬ 2 ∣ n := fun h2 => (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 h2)
    rw [Rpoly, coeff_C_mul, hQ, coeff_expand two_pos]
    simp [h2]

theorem natDegree_Qpoly (ℓ : ℕ) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    (Qpoly ℓ Δ).natDegree = 2 * ℓ := by
  have h := (shape ℓ Δ hΔ0 hΔ1).1
  rwa [Rpoly, natDegree_C_mul (inv_ne_zero (denom_ne_zero hΔ0 hΔ1 ℓ))] at h

/-- **LT20 Lemma 2 (ii).** -/
theorem lemma2ii : Lemma2ii := by
  intro ℓ Δ hΔ0 hΔ1
  have h12 : 1 / √(12 : ℝ) < 1 := by
    rw [div_lt_one (by positivity), show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hΔ1' : Δ < 1 := lt_of_le_of_lt hΔ1 h12
  refine ⟨fun x hx => ?_, Rpoly_eval_zero hΔ0 hΔ1' ℓ⟩
  -- `2Δ² ≤ 1/6 < 3 − 2√2`
  have hsq : Δ ^ 2 ≤ 1 / 12 := by
    have h := pow_le_pow_left₀ hΔ0.le hΔ1 2
    rwa [div_pow, Real.sq_sqrt (by norm_num), one_pow] at h
  have h17 : √(2 : ℝ) < 17 / 12 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hδ : 2 * Δ ^ 2 ≤ 3 - 2 * √2 := by linarith
  have h13 := lemma13 ℓ (2 * Δ ^ 2) (by positivity) hδ
  have hsqrt : √(2 * Δ ^ 2) = √2 * Δ := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hΔ0.le]
  rw [hsqrt] at h13
  have hT : 1 / 2 * Real.exp (√2 * ℓ * Δ) ≤ (Chebyshev.T ℝ ℓ).eval (cval Δ) := by
    calc 1 / 2 * Real.exp (√2 * ℓ * Δ) = 1 / 2 * Real.exp (ℓ * (√2 * Δ)) := by
          rw [show √2 * (ℓ : ℝ) * Δ = ℓ * (√2 * Δ) by ring]
      _ ≤ (Chebyshev.T ℝ ℓ).eval (1 + 2 * Δ ^ 2) := h13
      _ ≤ (Chebyshev.T ℝ ℓ).eval (cval Δ) :=
          T_mono ℓ (by nlinarith [sq_nonneg Δ]) (one_add_two_sq_le_cval hΔ0 hΔ1')
  have hTpos : 0 < (Chebyshev.T ℝ ℓ).eval (cval Δ) := by
    linarith [one_le_T ℓ (one_le_cval hΔ0 hΔ1')]
  rw [abs_Rpoly_eval hΔ0 hΔ1', div_le_iff₀ hTpos]
  have hQ := abs_Qpoly_le_one hΔ0 hΔ1' ℓ hx
  have hexp : Real.exp (-(√2 * ℓ * Δ)) * Real.exp (√2 * ℓ * Δ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpos := Real.exp_pos (-(√2 * ℓ * Δ))
  nlinarith [mul_le_mul_of_nonneg_left hT hpos.le]

/-- **LT20 Lemma 2 (iii).** -/
theorem lemma2iii : Lemma2iii := by
  intro ℓ Δ hΔ0 hΔ1 x hx
  have hTpos : 0 < (Chebyshev.T ℝ ℓ).eval (cval Δ) := by
    linarith [one_le_T ℓ (one_le_cval hΔ0 hΔ1)]
  rw [abs_Rpoly_eval hΔ0 hΔ1, div_le_one hTpos, Qpoly_eval]
  exact abs_T_le ℓ (one_le_cval hΔ0 hΔ1) (abs_arg_le_cval hΔ0 hΔ1 hx)

end

end QCertBench.EIGFILTER
