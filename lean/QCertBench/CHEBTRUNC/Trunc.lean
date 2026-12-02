import QCertBench.CHEBTRUNC.Series

/-!
# CHEBTRUNC — the truncation bound of Theorem 8.2

ATAP p. 43: "The first bound follows by estimating the sum of the coefficients `a_{n+1}, a_{n+2}, …`
using Theorem 8.1": `‖f - f_n‖ ≤ Σ_{k>n} |a_k| ≤ 2M Σ_{k>n} ρ^{-k} = 2Mρ^{-n}/(ρ - 1)`, with
`f = Σ a_k T_k` from `Series` and `|T_k| ≤ 1` on `[-1, 1]`.
-/

namespace QCertBench.CHEBTRUNC

open Complex Polynomial Polynomial.Chebyshev

/-- Theorem 8.1 in the form used below: `‖a_n‖ ≤ 2Mρ⁻¹ⁿ` for every `n`. -/
lemma norm_chebCoeff_le {ρ M : ℝ} {f : ℂ → ℂ} (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) (n : ℕ) :
    ‖chebCoeff (fun x : ℝ => f x) n‖ ≤ 2 * M * ρ⁻¹ ^ n := by
  obtain ⟨h0, hk⟩ := theorem81 ρ M f hρ hf hM
  have hM0 : 0 ≤ M :=
    le_trans (norm_nonneg _) (hM _ (ofReal_mem_bernsteinEllipse hρ (x := 0) ⟨by norm_num, by norm_num⟩))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, mul_one]; linarith
  · have := hk n hn
    rwa [zpow_neg, zpow_natCast, ← inv_pow] at this

lemma summable_norm_chebCoeff {ρ M : ℝ} {f : ℂ → ℂ} (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) :
    Summable fun n => ‖chebCoeff (fun x : ℝ => f x) n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_chebCoeff_le hρ hf hM)
    ((summable_geometric_of_lt_one (inv_nonneg.2 (by linarith)) (inv_lt_one_of_one_lt₀ hρ)).mul_left
      (2 * M))

/-- The tail estimate: if `‖b_k‖ ≤ Cρ⁻ᵏ`, then `‖Σ_{k>n} b_k‖ ≤ Cρ^{-n}/(ρ - 1)`. -/
lemma norm_tail_le {ρ C : ℝ} (hρ : 1 < ρ) {b : ℕ → ℂ} (hb : ∀ k, ‖b k‖ ≤ C * ρ⁻¹ ^ k) (n : ℕ)
    {S : ℂ} (hS : HasSum (fun i => b (i + (n + 1))) S) :
    ‖S‖ ≤ C * ρ ^ (-(n : ℤ)) / (ρ - 1) := by
  have hρ0 : 0 < ρ := by linarith
  have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.2 hρ0.le
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (C * ρ⁻¹ ^ (n + 1))
  have hle := hS.norm_le_of_bounded hg fun i => by
    have := hb (i + (n + 1))
    rwa [pow_add, mul_comm (ρ⁻¹ ^ i), ← mul_assoc] at this
  calc ‖S‖ ≤ C * ρ⁻¹ ^ (n + 1) * (1 - ρ⁻¹)⁻¹ := hle
    _ = C * ρ ^ (-(n : ℤ)) / (ρ - 1) := by
        have hne : ρ - 1 ≠ 0 := by linarith
        rw [zpow_neg, zpow_natCast, inv_pow, pow_succ]
        field_simp

lemma norm_chebT_le {k : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : ‖chebT k x‖ ≤ 1 := by
  rw [chebT, norm_real, Real.norm_eq_abs]
  exact abs_eval_T_real_le_one _ (abs_le.2 ⟨hx.1, hx.2⟩)

/-- **The truncation bound of ATAP Theorem 8.2**, for every `n ≥ 0`. -/
theorem trunc_bound {ρ M : ℝ} {f : ℂ → ℂ} (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖f x - chebTrunc (fun x : ℝ => f x) n x‖ ≤ 2 * M * ρ ^ (-(n : ℤ)) / (ρ - 1) := by
  have hser := hasSum_chebSeries (continuousOn_restrict hρ hf) (summable_norm_chebCoeff hρ hf hM) hx
  have htail := (hasSum_nat_add_iff' (n + 1)).2 hser
  refine norm_tail_le hρ (b := fun k => chebCoeff (fun x : ℝ => f x) k * chebT k x)
    (fun k => ?_) n htail
  rw [norm_mul]
  calc ‖chebCoeff (fun x : ℝ => f x) k‖ * ‖chebT k x‖ ≤ ‖chebCoeff (fun x : ℝ => f x) k‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_chebT_le hx) (norm_nonneg _)
    _ ≤ 2 * M * ρ⁻¹ ^ k := by rw [mul_one]; exact norm_chebCoeff_le hρ hf hM k

end QCertBench.CHEBTRUNC
