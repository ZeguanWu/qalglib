import QCertBench.FOURIER1X.Gauss

/-!
# FOURIER1X: Lemma 13 (Poisson summation for the Gaussian)

`CKS` proves (32) by the Poisson summation formula for Schwartz functions, citing [HN01]. Mathlib proves the case
needed here, Poisson summation for Gaussians with a complex shift (`Complex.tsum_exp_neg_quadratic`):
`Σ_n e^{−πan² + 2πbn} = a^{−1/2} Σ_n e^{−(π/a)(n + ib)²}`. With `a = Δ_z²/(2π)` and `b = −iωΔ_z/(2π)` the left side is
`Δ_z⁻¹` times the right side of (32), and the right side is `√(2π)/Δ_z` times its left side.
Summability comes from Jacobi's theta terms (`summable_jacobiTheta₂_term_iff`).
-/

namespace QCertBench.FOURIER1X

noncomputable section

/-- `Σ_n e^{−πAn² + 2πBn}` converges for `Re A > 0`. -/
lemma summable_cexp_quad {A : ℂ} (hA : 0 < A.re) (B : ℂ) :
    Summable (fun n : ℤ => Complex.exp (-Real.pi * A * n ^ 2 + 2 * Real.pi * B * n)) := by
  refine ((summable_jacobiTheta₂_term_iff (-Complex.I * B) (Complex.I * A)).2 ?_).congr fun n => ?_
  · simpa [Complex.mul_im] using hA
  · simp only [jacobiTheta₂_term]
    congr 1
    linear_combination (Real.pi * A * (n : ℂ) ^ 2 - 2 * Real.pi * B * n) * Complex.I_mul_I

/-- The left terms of (32) in the shape of `summable_cexp_quad`. -/
lemma lhs_term_eq (ω Δz : ℝ) (hΔ : 0 < Δz) (k : ℤ) :
    ((Real.exp (-(ω + 2 * Real.pi * k / Δz) ^ 2 / 2) : ℝ) : ℂ) =
      Complex.exp ((-ω ^ 2 / 2 : ℝ)) *
        Complex.exp (-Real.pi * ((2 * Real.pi / Δz ^ 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 +
          2 * Real.pi * ((-ω / Δz : ℝ) : ℂ) * k) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have : (Δz : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
  push_cast
  field_simp
  ring

/-- The right terms of (32) as `Δ_z e^{−πan² + 2πbn}`. -/
lemma rhs_term_eq (ω Δz : ℝ) (k : ℤ) :
    (Δz : ℂ) * (Real.exp (-(gridZ Δz k) ^ 2 / 2) : ℂ) * Complex.exp (-Complex.I * ((ω * gridZ Δz k : ℝ) : ℂ)) =
      Δz * Complex.exp (-Real.pi * ((Δz ^ 2 / (2 * Real.pi) : ℝ) : ℂ) * (k : ℂ) ^ 2 +
        2 * Real.pi * (-Complex.I * ((ω * Δz / (2 * Real.pi) : ℝ) : ℂ)) * k) := by
  rw [mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold gridZ
  push_cast
  field_simp

/-- The terms `e^{−(π/a)(n + ib)²}` of Mathlib's right side are the left terms of (32). -/
lemma poisson_term_eq (ω Δz : ℝ) (hΔ : 0 < Δz) (k : ℤ) :
    Complex.exp (-Real.pi / ((Δz ^ 2 / (2 * Real.pi) : ℝ) : ℂ) *
        ((k : ℂ) + Complex.I * (-Complex.I * ((ω * Δz / (2 * Real.pi) : ℝ) : ℂ))) ^ 2) =
      ((Real.exp (-(ω + 2 * Real.pi * k / Δz) ^ 2 / 2) : ℝ) : ℂ) := by
  have hI : Complex.I * (-Complex.I * ((ω * Δz / (2 * Real.pi) : ℝ) : ℂ)) =
      ((ω * Δz / (2 * Real.pi) : ℝ) : ℂ) := by
    linear_combination (-((ω * Δz / (2 * Real.pi) : ℝ) : ℂ)) * Complex.I_mul_I
  rw [hI, Complex.ofReal_exp]
  congr 1
  have : (Δz : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- `a^{1/2} = Δ_z/√(2π)` for `a = Δ_z²/(2π)`. -/
lemma cpow_half_eq (Δz : ℝ) (hΔ : 0 < Δz) :
    ((Δz ^ 2 / (2 * Real.pi) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Δz / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hΔ.le]

/-- **`CKS` Lemma 13.** -/
theorem lemma13 : Lemma13 := by
  intro ω Δz hΔ
  have hA : 0 < (((Δz ^ 2 / (2 * Real.pi) : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]
    positivity
  have hA' : 0 < (((2 * Real.pi / Δz ^ 2 : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]
    positivity
  have hLc : Summable (fun k : ℤ => ((Real.exp (-(ω + 2 * Real.pi * k / Δz) ^ 2 / 2) : ℝ) : ℂ)) := by
    refine ((summable_cexp_quad hA' (((-ω / Δz : ℝ) : ℂ))).mul_left
      (Complex.exp ((-ω ^ 2 / 2 : ℝ)))).congr fun k => ?_
    rw [lhs_term_eq ω Δz hΔ k]
  have hL : Summable (fun k : ℤ => Real.exp (-(ω + 2 * Real.pi * k / Δz) ^ 2 / 2)) :=
    Complex.summable_ofReal.mp hLc
  have hR : Summable (fun k : ℤ => (Δz : ℂ) * (Real.exp (-(gridZ Δz k) ^ 2 / 2) : ℂ) *
      Complex.exp (-Complex.I * ((ω * gridZ Δz k : ℝ) : ℂ))) := by
    refine ((summable_cexp_quad hA (-Complex.I * ((ω * Δz / (2 * Real.pi) : ℝ) : ℂ))).mul_left
      (Δz : ℂ)).congr fun k => ?_
    rw [rhs_term_eq]
  refine ⟨hL, hR, ?_⟩
  have hP := Complex.tsum_exp_neg_quadratic hA (-Complex.I * ((ω * Δz / (2 * Real.pi) : ℝ) : ℂ))
  simp_rw [poisson_term_eq ω Δz hΔ, cpow_half_eq Δz hΔ] at hP
  simp_rw [rhs_term_eq ω Δz]
  rw [tsum_mul_left, hP, Complex.ofReal_tsum]
  have h1 : (Δz : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have h2 := sqrt_two_pi_ne
  push_cast
  field_simp
