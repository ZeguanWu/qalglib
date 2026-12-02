import QCertBench.FEJERRIESZ.Statement

/-!
# FEJERRIESZ: sanity checks

The hypotheses of `QCertBench.FEJERRIESZ.Statement` hold together, and `trigPoly` is the printed
sum, on the cases the brief names:
* `H = c` constant, `c ≥ 0` (`trigPoly_const`, `hyp_const`), with `Q = √c` (`fr_const`);
* `H = 2 + 2cos θ = |1 + e^{iθ}|²` (`trigPoly_two_cos`, `hyp_two_cos`, `fr_two_cos`);
* `P = (1 + x)/2` satisfies both hypotheses of `ComplementExact` (`hyp_half`, `strict_half`), and
  `P = x` satisfies the hypothesis of `Theorem4FwdAsPrinted` (`hyp_X`).
-/

namespace QCertBench.FEJERRIESZ

open Complex Polynomial

noncomputable section

/-- `H = c`: `h₀ = c`, all other coefficients `0`, `d = 0`. -/
def hConst (c : ℂ) : ℤ → ℂ := fun k => if k = 0 then c else 0

theorem trigPoly_const (c : ℂ) (θ : ℝ) : trigPoly 0 (hConst c) θ = c := by
  simp [trigPoly, hConst]

theorem hyp_const (c : ℝ) (hc : 0 ≤ c) (θ : ℝ) :
    (trigPoly 0 (hConst c) θ).im = 0 ∧ 0 ≤ (trigPoly 0 (hConst c) θ).re := by
  rw [trigPoly_const]
  simp [hc]

theorem fr_const (c : ℝ) (hc : 0 ≤ c) (θ : ℝ) :
    trigPoly 0 (hConst c) θ = ((‖(C ((Real.sqrt c : ℝ) : ℂ) : ℂ[X]).eval (cexp (θ * I))‖ ^ 2 : ℝ) : ℂ) := by
  rw [trigPoly_const, eval_C, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hc]

/-- `H = 2 + 2cos θ`: `h₀ = 2`, `h₁ = h₋₁ = 1`, `d = 1`. -/
def hTwoCos : ℤ → ℂ := fun k => if k = 0 then 2 else if k = 1 ∨ k = -1 then 1 else 0

theorem trigPoly_two_cos (θ : ℝ) : trigPoly 1 hTwoCos θ = ((2 + 2 * Real.cos θ : ℝ) : ℂ) := by
  have hs : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [trigPoly, hs]
  simp only [Finset.sum_insert, Finset.sum_singleton, hTwoCos]
  norm_num
  rw [Complex.cos, show -((θ : ℂ) * I) = -(θ : ℂ) * I by ring]
  ring

theorem hyp_two_cos (θ : ℝ) :
    (trigPoly 1 hTwoCos θ).im = 0 ∧ 0 ≤ (trigPoly 1 hTwoCos θ).re := by
  rw [trigPoly_two_cos, Complex.ofReal_im, Complex.ofReal_re]
  have := Real.neg_one_le_cos θ
  constructor
  · rfl
  · linarith

theorem fr_two_cos (θ : ℝ) :
    trigPoly 1 hTwoCos θ = ((‖(1 + X : ℂ[X]).eval (cexp (θ * I))‖ ^ 2 : ℝ) : ℂ) := by
  rw [trigPoly_two_cos, eval_add, eval_one, eval_X]
  congr 1
  rw [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, one_re, one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have := Real.sin_sq_add_cos_sq θ
  linear_combination (-1 : ℝ) * this

/-- `P = (1 + x)/2` has `|P| ≤ 1` on the circle. -/
theorem hyp_half (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(C (1 / 2 : ℂ) * (1 + X) : ℂ[X]).eval z‖ ^ 2 ≤ 1 := by
  rw [eval_mul, eval_C, eval_add, eval_one, eval_X, norm_mul]
  have h1 : ‖(1 : ℂ) + z‖ ≤ 2 := by
    calc ‖(1 : ℂ) + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ = 2 := by rw [norm_one, hz]; norm_num
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h2]
  have h0 : 0 ≤ ‖(1 : ℂ) + z‖ := norm_nonneg _
  nlinarith

/-- … and `|P| < 1` at `z = −1`. -/
theorem strict_half :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖(C (1 / 2 : ℂ) * (1 + X) : ℂ[X]).eval z‖ ^ 2 < 1 :=
  ⟨-1, by simp, by simp⟩

/-- `P = x` has `|P|² ≤ 1` on the circle (with equality). -/
theorem hyp_X (z : ℂ) (hz : ‖z‖ = 1) : ‖(X : ℂ[X]).eval z‖ ^ 2 ≤ 1 := by
  rw [eval_X, hz]
  norm_num

end

end QCertBench.FEJERRIESZ
