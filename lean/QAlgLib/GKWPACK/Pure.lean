import QAlgLib.GKWPACK.Basic
import QAlgLib.TRACEDIST.Pure

/-!
# GKWPACK: Eqs. (66)–(68)

GKW24 (arXiv:2411.04790v3) p. 25, in the proof of Fact 4.7. For unit vectors `φ, ψ` with
`z = ⟨φ|ψ⟩`: the trace distance of the pure states is `√(1 − |z|²)` (item TRACEDIST's
`pureStates_claim`), which is at least `√(1 − |z|) = (1/√2)√(2 − 2|z|)` since `|z| ≤ 1`; the largest
value of `Re(e^{iθ} z)` over `θ ∈ [0, 2π)` is `|z|`, taken at `θ ≡ −arg z`; and
`‖φ − e^{iθ}ψ‖² = 2 − 2 Re(e^{iθ} z)`, so the smallest value of `‖φ − e^{iθ}ψ‖` is `√(2 − 2|z|)`.
-/

namespace QAlgLib.GKWPACK

open QAlgLib.DENSITY QAlgLib.TRACEDIST
open scoped InnerProductSpace

noncomputable section

/-- The angle in `[0, 2π)` congruent to `−arg z`. -/
def phaseAngle (z : ℂ) : ℝ :=
  if Complex.arg z ≤ 0 then -Complex.arg z else 2 * Real.pi - Complex.arg z

lemma phaseAngle_mem (z : ℂ) : phaseAngle z ∈ Set.Ico 0 (2 * Real.pi) := by
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  have hpi := Real.pi_pos
  unfold phaseAngle
  split_ifs with h
  · constructor <;> linarith
  · constructor <;> linarith

lemma exp_phaseAngle (z : ℂ) :
    Complex.exp (phaseAngle z * Complex.I) = Complex.exp (-(Complex.arg z : ℂ) * Complex.I) := by
  unfold phaseAngle
  split_ifs with h
  · push_cast
    ring_nf
  · push_cast
    rw [show (2 * (Real.pi : ℂ) - Complex.arg z) * Complex.I =
        -(Complex.arg z : ℂ) * Complex.I + 2 * Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- `e^{iθ} z = |z|` at `θ = phaseAngle z`. -/
lemma exp_phaseAngle_mul (z : ℂ) :
    Complex.exp (phaseAngle z * Complex.I) * z = (‖z‖ : ℂ) := by
  have hz := Complex.norm_mul_exp_arg_mul_I z
  rw [exp_phaseAngle]
  calc Complex.exp (-(Complex.arg z : ℂ) * Complex.I) * z
      = Complex.exp (-(Complex.arg z : ℂ) * Complex.I) *
          ((‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I)) := by rw [hz]
    _ = (‖z‖ : ℂ) * Complex.exp (-(Complex.arg z : ℂ) * Complex.I + Complex.arg z * Complex.I) := by
        rw [Complex.exp_add]; ring
    _ = (‖z‖ : ℂ) := by
        rw [show -(Complex.arg z : ℂ) * Complex.I + Complex.arg z * Complex.I = 0 by ring,
          Complex.exp_zero, mul_one]

/-- `Re(e^{iθ} z) ≤ |z|`. -/
lemma re_exp_mul_le (z : ℂ) (θ : ℝ) : (Complex.exp (θ * Complex.I) * z).re ≤ ‖z‖ :=
  calc (Complex.exp (θ * Complex.I) * z).re ≤ ‖Complex.exp (θ * Complex.I) * z‖ :=
        Complex.re_le_norm _
    _ = ‖z‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- `‖φ − e^{iθ}ψ‖² = 2 − 2 Re(e^{iθ}⟨φ|ψ⟩)` for unit vectors. -/
lemma norm_sub_exp_smul_sq {ι : Type*} [Fintype ι] (φ ψ : EuclideanSpace ℂ ι) (hφ : ‖φ‖ = 1)
    (hψ : ‖ψ‖ = 1) (θ : ℝ) :
    ‖φ - Complex.exp (θ * Complex.I) • ψ‖ ^ 2 =
      2 - 2 * (Complex.exp (θ * Complex.I) * ⟪φ, ψ⟫_ℂ).re := by
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_exp_ofReal_mul_I, hφ, hψ]
  simp only [RCLike.re_to_complex]
  ring

lemma norm_sub_exp_smul_eq {ι : Type*} [Fintype ι] (φ ψ : EuclideanSpace ℂ ι) (hφ : ‖φ‖ = 1)
    (hψ : ‖ψ‖ = 1) (θ : ℝ) :
    ‖φ - Complex.exp (θ * Complex.I) • ψ‖ =
      √(2 - 2 * (Complex.exp (θ * Complex.I) * ⟪φ, ψ⟫_ℂ).re) := by
  rw [← norm_sub_exp_smul_sq φ ψ hφ hψ θ, Real.sqrt_sq (norm_nonneg _)]

/-- **Eqs. (66)–(68).** -/
theorem eq_66_68 : Eq_66_68 := by
  intro ι _ _ φ ψ hφ hψ
  have hc0 : 0 ≤ ‖⟪φ, ψ⟫_ℂ‖ := norm_nonneg _
  have hc1 : ‖⟪φ, ψ⟫_ℂ‖ ≤ 1 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) φ ψ
    rwa [hφ, hψ, mul_one] at h
  have hmax : (Complex.exp (phaseAngle ⟪φ, ψ⟫_ℂ * Complex.I) * ⟪φ, ψ⟫_ℂ).re = ‖⟪φ, ψ⟫_ℂ‖ := by
    rw [exp_phaseAngle_mul, Complex.ofReal_re]
  refine ⟨(pureStates_claim ι φ ψ hφ hψ).2.2, ?_, ?_, ?_, ?_⟩
  · exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hc1 hc0])
  · rw [show (2 : ℝ) - 2 * ‖⟪φ, ψ⟫_ℂ‖ = 2 * (1 - ‖⟪φ, ψ⟫_ℂ‖) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc, one_div,
      inv_mul_cancel₀ (by positivity : √(2 : ℝ) ≠ 0), one_mul]
  · refine ⟨⟨phaseAngle ⟪φ, ψ⟫_ℂ, phaseAngle_mem _, hmax⟩, ?_⟩
    rintro _ ⟨θ, -, rfl⟩
    exact re_exp_mul_le _ θ
  · refine ⟨⟨phaseAngle ⟪φ, ψ⟫_ℂ, phaseAngle_mem _, ?_⟩, ?_⟩
    · dsimp only
      rw [norm_sub_exp_smul_eq φ ψ hφ hψ, hmax]
    · rintro _ ⟨θ, -, rfl⟩
      dsimp only
      rw [norm_sub_exp_smul_eq φ ψ hφ hψ]
      exact Real.sqrt_le_sqrt (by linarith [re_exp_mul_le ⟪φ, ψ⟫_ℂ θ])

end

end QAlgLib.GKWPACK
