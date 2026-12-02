import QCertBench.CAUCHY.Statement

/-!
# CAUCHY: checks of the definitions, written before the freeze

These show that the definitions of `Statement.lean` mean what its header says, and that the
hypotheses of `ResolventFormula` and `CircleFormula` can hold together for every Hermitian `H`.
They use no result of the proof. `QCertBench.CAUCHY.Sanity` has the checks that need the proof.
-/

namespace QCertBench.CAUCHY

open MeasureTheory Set

/-- A circle is a contour. -/
theorem isPiecewiseC1_circle (c : ℂ) (R : ℝ) :
    IsPiecewiseC1 (circleMap c R) 0 (2 * Real.pi) :=
  .piece (by positivity) (contDiff_circleMap c R).contDiffOn

/-- `pathIntegral` on a circle is Mathlib's `circleIntegral`, so the orientation is positive. -/
theorem pathIntegral_circle (c : ℂ) (R : ℝ) (f : ℂ → ℂ) :
    pathIntegral (circleMap c R) 0 (2 * Real.pi) f = ∮ z in C(c, R), f z := by
  simp [pathIntegral, circleIntegral, mul_comm]

/-- The entries of `matrixPathIntegral` are the integrals of the entries. -/
theorem matrixPathIntegral_apply {m n : Type*} (γ : ℝ → ℂ) (a b : ℝ) (F : ℂ → Matrix m n ℂ) (i : m)
    (j : n) : matrixPathIntegral γ a b F i j = ∫ t in a..b, F (γ t) i j * deriv γ t :=
  rfl

/-- A circle in a closed disc inside `U` is null-homotopic in `U`. -/
theorem nullHomotopic_circle {U : Set ℂ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hU : Metric.closedBall c R ⊆ U) : NullHomotopic U 0 (2 * Real.pi) (circleMap c R) := by
  refine ⟨c, by simpa using (periodic_circleMap c R 0).symm, rfl, fun t s => circleMap c (R * (1 - s)) t, ⟨?_, ?_, ?_⟩, ?_⟩
  · apply Continuous.continuousOn
    simp only [Function.uncurry_def, circleMap]
    fun_prop
  · intro t _ s hs
    apply hU
    rw [Metric.mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
      abs_of_nonneg (mul_nonneg hR (sub_nonneg.2 hs.2))]
    nlinarith [hs.1]
  · intro t _
    simp [circleMap]
  · intro s _
    simpa using (periodic_circleMap c (R * (1 - s)) 0).symm

/-- A circle winds once around the points of its open disc. -/
theorem windingNumber_circle {c w : ℂ} {R : ℝ} (hw : w ∈ Metric.ball c R) :
    windingNumber (circleMap c R) 0 (2 * Real.pi) w = 1 := by
  rw [windingNumber, pathIntegral_circle, circleIntegral.integral_sub_inv_of_mem_ball hw]
  exact inv_mul_cancel₀ (by simp [Real.pi_ne_zero])

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

/-- `hermFun` of the constant `1` is the identity. -/
theorem hermFun_one (hH : H.IsHermitian) : hermFun hH (fun _ => 1) = 1 := by
  simp [hermFun]

/-- `hermFun` of the identity function is `H`. -/
theorem hermFun_id (hH : H.IsHermitian) : hermFun hH (fun u => u) = H := by
  conv_rhs => rw [hH.spectral_theorem]
  simp [hermFun, Unitary.conjStarAlgAut_apply, Function.comp_def]

/-- The hypotheses of `ResolventFormula` and `CircleFormula` hold together for every Hermitian `H`:
a circle around `0` of radius larger than every eigenvalue, in `U = ℂ`, for any entire `f`. -/
theorem resolvent_hypotheses_hold (hH : H.IsHermitian) :
    ∃ R : ℝ, 0 < R ∧ (∀ j, (hH.eigenvalues j : ℂ) ∈ Metric.ball (0 : ℂ) R) ∧
      NullHomotopic univ 0 (2 * Real.pi) (circleMap 0 R) ∧
      (∀ t ∈ Icc 0 (2 * Real.pi), ∀ j, circleMap 0 R t ≠ (hH.eigenvalues j : ℂ)) ∧
      ∀ j, windingNumber (circleMap 0 R) 0 (2 * Real.pi) (hH.eigenvalues j : ℂ) = 1 := by
  set R : ℝ := 1 + ∑ j, |hH.eigenvalues j| with hRdef
  have hsum : 0 ≤ ∑ j, |hH.eigenvalues j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hR : 0 < R := by positivity
  have hball : ∀ j, (hH.eigenvalues j : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    intro j
    have : |hH.eigenvalues j| ≤ ∑ j, |hH.eigenvalues j| :=
      Finset.single_le_sum (f := fun j => |hH.eigenvalues j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    linarith
  refine ⟨R, hR, hball, nullHomotopic_circle hR.le (subset_univ _), ?_,
    fun j => windingNumber_circle (hball j)⟩
  intro t _ j h
  have h1 := hball j
  rw [← h, Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hR] at h1
  exact lt_irrefl _ h1

end QCertBench.CAUCHY
