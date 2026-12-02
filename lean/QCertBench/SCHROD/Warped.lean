import QCertBench.SCHROD.Basic

/-!
# SCHROD: Eqs. (3), (4), (11)–(13)

`u(t) = e^{−tH}u₀` solves (3) (`hasDerivAt_heatSol`); the warped `w = e^{−p}u` has `∂ₚw = −w` and
`∂ₜw = H∂ₚw` (the "simple calculation" of Appendix A); `∫₀^∞ w dp = u` because `∫₀^∞ e^{−p} dp = 1`,
and `e^{p}w = u`.
-/

namespace QCertBench.SCHROD

open Matrix MeasureTheory Set
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem heatSol_zero (H : Matrix ι ι ℂ) (u₀ : EuclideanSpace ℂ ι) : heatSol H u₀ 0 = u₀ := by
  simp [heatSol, TROTTER.expPath_zero, mv_one]

/-- `∂ₜu = −Hu`. -/
theorem hasDerivAt_heatSol (H : Matrix ι ι ℂ) (u₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    HasDerivAt (heatSol H u₀) (-(mv H (heatSol H u₀ t))) t := by
  have h := hasDerivAt_mv (TROTTER.hasDerivAt_expPath (-H) t) u₀
  rw [mv_mul, mv_neg] at h
  exact h

/-- `d/dq e^{−q} = −e^{−q}`, as a complex number. -/
theorem hasDerivAt_expNeg (p : ℝ) :
    HasDerivAt (fun q : ℝ => ((Real.exp (-q) : ℝ) : ℂ)) (-((Real.exp (-p) : ℝ) : ℂ)) p := by
  have h := ((hasDerivAt_neg p).exp).ofReal_comp
  convert h using 1
  push_cast
  ring

/-- `e^{p}e^{−p} = 1`, as complex numbers. -/
theorem exp_mul_expNeg (p : ℝ) : ((Real.exp p : ℝ) : ℂ) * ((Real.exp (-p) : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]

theorem warped_holds (ι : Type) [Fintype ι] [DecidableEq ι] : Warped ι := by
  intro H u₀ _
  refine ⟨heatSol_zero H u₀, hasDerivAt_heatSol H u₀, fun t p _ => ⟨?_, ?_⟩⟩
  · have h := (hasDerivAt_heatSol H u₀ t).const_smul ((Real.exp (-p) : ℝ) : ℂ)
    refine h.congr_deriv ?_
    simp only [warp, map_neg, map_smul, smul_neg]
  · have h := (hasDerivAt_expNeg p).smul_const (heatSol H u₀ t)
    refine h.congr_deriv ?_
    simp only [warp, neg_smul]

/-- `∫₀^∞ w(t, p) dp = u(t)`. -/
theorem integral_warp (H : Matrix ι ι ℂ) (u₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    (∫ p in Ioi (0 : ℝ), warp H u₀ t p) = heatSol H u₀ t := by
  simp only [warp]
  rw [integral_smul_const, integral_complex_ofReal, integral_exp_neg_Ioi_zero, Complex.ofReal_one,
    one_smul]

theorem recover_holds (ι : Type) [Fintype ι] [DecidableEq ι] : Recover ι := by
  intro H u₀ t _
  refine ⟨integral_warp H u₀ t, ?_, fun p _ => ?_⟩
  · rw [integral_indicator measurableSet_Ioi, integral_warp]
  · rw [warp, smul_smul, exp_mul_expNeg, one_smul]

end

end QCertBench.SCHROD
