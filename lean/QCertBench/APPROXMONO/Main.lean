import QCertBench.APPROXMONO.Coins

/-!
# APPROXMONO: main theorem

`SV14` Theorems 3.1, 3.2, Equation (3.1), the degree bound, Theorem 3.3 with "Hence". The proof of
Theorem 3.3 is the source's display on p. 23: by Theorem 3.1, `p_{s,d}(x) − x^s` is minus the dropped
terms; each `|T_D(x)| ≤ 1` (Proposition 2.3); the fraction of dropped terms is the tail bound.

`error_le` and `error_le_of_ceil_le` are the same bounds beyond the printed range, with Lean's `x / 0 = 0`
at `s = 0`, for later items: `approxexp` uses `p_{i,d}` for every `i ≥ 0`, including `i = 0`.
-/

namespace QCertBench.APPROXMONO

open MeasureTheory ProbabilityTheory Polynomial

noncomputable section

universe u

/-- `p_{s,d}(x) − x^s` is minus the average of the dropped terms. -/
theorem eval_p_sub (s d : ℕ) (x : ℝ) :
    (p s d).eval x - x ^ s = -(((2 : ℝ) ^ s)⁻¹ * ∑ σ : Fin s → Bool,
      (Chebyshev.T ℝ (patternSum σ)).eval x * (if (d : ℤ) < |patternSum σ| then 1 else 0)) := by
  have h2 : ((2 : ℝ) ^ s) ≠ 0 := by positivity
  have hx : x ^ s = ((2 : ℝ) ^ s)⁻¹ * ∑ σ : Fin s → Bool, (Chebyshev.T ℝ (patternSum σ)).eval x := by
    rw [sum_eval_T]; field_simp
  rw [eval_p, hx, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : |patternSum σ| ≤ (d : ℤ)
  · simp [h, not_lt.2 h]
  · simp [h, not_le.1 h]

/-- **`SV14` Theorem 3.3, the bound,** for every `s, d`. At `s = 0` the right side is `2`. -/
theorem error_le (s d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(p s d).eval x - x ^ s| ≤ 2 * Real.exp (-(d : ℝ) ^ 2 / (2 * s)) := by
  have habs : |x| ≤ 1 := abs_le.2 hx
  rw [eval_p_sub, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ s)⁻¹)]
  refine le_trans ?_ (fraction_abs_gt_le s d)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [abs_mul]
  have hT := Chebyshev.abs_eval_T_real_le_one (patternSum σ) habs
  split_ifs <;> simp [hT]

/-- `2e^{−d²/2s} ≤ δ` at `d ≥ ⌈√(2s log(2/δ))⌉`, for `s > 0`, and for every `δ > 0`. -/
theorem bound_le_of_ceil_le {s d : ℕ} (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ)
    (hd : ⌈Real.sqrt (2 * s * Real.log (2 / δ))⌉₊ ≤ d) :
    2 * Real.exp (-(d : ℝ) ^ 2 / (2 * s)) ≤ δ := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  by_cases hlog : Real.log (2 / δ) ≤ 0
  · -- `δ ≥ 2`: the bound is at most `2`. For `δ > 2` the printed root has no real value (R7)
    have h1 : 2 / δ ≤ 1 := by
      by_contra hc
      exact absurd (Real.log_pos (not_le.1 hc)) (not_lt.2 hlog)
    have h2 : (2 : ℝ) ≤ δ := by rwa [div_le_one hδ] at h1
    have h3 : Real.exp (-(d : ℝ) ^ 2 / (2 * s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (d : ℝ)]) (by positivity)
    linarith
  · have hlog' : 0 < Real.log (2 / δ) := not_le.1 hlog
    have hsq : 2 * s * Real.log (2 / δ) ≤ (d : ℝ) ^ 2 := by
      have h1 : Real.sqrt (2 * s * Real.log (2 / δ)) ≤ d :=
        (Nat.le_ceil _).trans (by exact_mod_cast hd)
      exact (Real.sqrt_le_left (Nat.cast_nonneg d)).1 h1
    have hexp : -(d : ℝ) ^ 2 / (2 * s) ≤ -Real.log (2 / δ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h4 : Real.exp (-(d : ℝ) ^ 2 / (2 * s)) ≤ Real.exp (-Real.log (2 / δ)) :=
      Real.exp_le_exp.2 hexp
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h4
    linarith

/-- **`SV14` Theorem 3.3, "Hence",** for `s > 0` and every `d`, including `d = 0`. -/
theorem error_le_of_ceil_le {s d : ℕ} (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ)
    (hd : ⌈Real.sqrt (2 * s * Real.log (2 / δ))⌉₊ ≤ d) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(p s d).eval x - x ^ s| ≤ δ :=
  (error_le s d hx).trans (bound_le_of_ceil_le hs hδ hd)

/-- **`SV14` Theorem 3.1.** -/
theorem theorem31 : Theorem31.{u} := by
  intro s Ω _ P _ Y h x
  have hb := h.integrable_and_integral fun z => (Chebyshev.T ℝ z).eval x
  refine ⟨hb.1, ?_⟩
  rw [hb.2, sum_eval_T]
  field_simp

/-- **`SV14` Theorem 3.2.** -/
theorem theorem32 : Theorem32.{u} := by
  intro s _ Ω _ P _ Y h a ha
  exact ⟨h.prob_ge_eq_prob_le a, h.prob_ge_le ha⟩

/-- **`SV14` Equation (3.1).** -/
theorem eq31 : Eq31.{u} := by
  intro s d Ω _ P _ Y h x
  have hb := h.integrable_and_integral fun z =>
    (Chebyshev.T ℝ z).eval x * if |z| ≤ (d : ℤ) then 1 else 0
  exact ⟨hb.1, by rw [hb.2, eval_p]⟩

/-- **The target:** `SV14` Theorems 3.1, 3.2, Equation (3.1), the degree bound, Theorem 3.3 with
"Hence". -/
theorem statement : Statement.{u} where
  theorem31 := theorem31
  theorem32 := theorem32
  eq31 := eq31
  degree := natDegree_p_le
  theorem33 := fun s d _ _ _ hx => error_le s d hx
  theorem33Hence := fun _ _ hs _ _ hδ hd _ hx => error_le_of_ceil_le hs hδ hd hx

end

end QCertBench.APPROXMONO
