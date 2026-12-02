import QCertBench.CAUCHY.Main

/-!
# CAUCHY: sanity checks that use the proof

`SanityDefs.lean` has the checks of the definitions, written before the freeze. Here:
* `contour_only_not_enough`: a region that contains the contour without its interior is not enough;
* `homotopic_example`: two different paths that the homotopy form applies to;
* `all23_integrand`, `all23_S3`: ALL23's own integrand meets the hypotheses, which gives (S3);
* `circle_one`, `circle_id`: the block's formula at `f = 1` and at `f = id`;
* `residue_idempotent`: when the winding numbers are `0` or `1`, `ResidueForm` at `f = 1` gives an
  idempotent, which is what `riesz` needs;
* `hermFun_eq_cfc`: `hermFun` is Mathlib's functional calculus, so no choice of eigenbasis matters;
* `EntrywiseAnalyticOn.of_differentiableOn`, `matrixPathIntegral_eq_integral`: the bridge to the
  normed-space language of DUHAMEL and TORDERED (reading R5).
-/

namespace QCertBench.CAUCHY

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

/-- Hypothesis `NullHomotopic` matters: `1/z` is analytic on a region containing the unit circle but
not its interior, and its integral is `2πi`. So the circle is not null-homotopic in that region. -/
theorem contour_only_not_enough :
    AnalyticOnNhd ℂ (fun z : ℂ => z⁻¹) {0}ᶜ ∧
      (∀ t, circleMap 0 1 t ∈ ({0}ᶜ : Set ℂ)) ∧
      pathIntegral (circleMap 0 1) 0 (2 * Real.pi) (fun z => z⁻¹) = 2 * Real.pi * Complex.I ∧
      ¬ NullHomotopic {0}ᶜ 0 (2 * Real.pi) (circleMap 0 1) := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) {0}ᶜ := fun z hz =>
    (differentiableAt_inv hz).differentiableWithinAt
  have hval : pathIntegral (circleMap 0 1) 0 (2 * Real.pi) (fun z => z⁻¹) =
      2 * Real.pi * Complex.I := by
    rw [pathIntegral_circle]
    have := circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (w := 0) (R := 1) (by simp)
    simpa using this
  refine ⟨hd.analyticOnNhd isOpen_compl_singleton, fun t => ?_, hval, fun hn => ?_⟩
  · simp [circleMap, Complex.exp_ne_zero]
  · have := pathIntegral_nullHomotopic isOpen_compl_singleton hd (isPiecewiseC1_circle 0 1) hn
    rw [hval] at this
    simp [Real.pi_ne_zero] at this

/-- Two different paths from `0` to `1` that are homotopic in `ℂ`. -/
theorem homotopic_example :
    Homotopic univ 0 1 (fun t : ℝ => (t : ℂ)) (fun t : ℝ => (t : ℂ) ^ 2) := by
  refine ⟨by simp, by simp, fun t s => (1 - s : ℂ) * t + s * (t : ℂ) ^ 2, ⟨?_, by simp, ?_⟩, ?_⟩
  · apply Continuous.continuousOn
    simp only [Function.uncurry_def]
    fun_prop
  · intro t _
    simp
  · intro s _
    simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An entry, as a continuous linear map for the `L²` operator norm. -/
noncomputable def entryCLM (i j : ι) : Matrix ι ι ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)

omit [DecidableEq ι] in
theorem entryCLM_apply (i j : ι) (A : Matrix ι ι ℂ) : entryCLM i j A = A i j :=
  rfl

/-- A function differentiable for the `L²` operator norm on an open set is entrywise analytic. -/
theorem EntrywiseAnalyticOn.of_differentiableOn {F : ℂ → Matrix ι ι ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) : EntrywiseAnalyticOn F U := fun i j =>
  ((entryCLM i j).differentiable.comp_differentiableOn hF).analyticOnNhd hU

/-- With a continuous integrand, the entrywise integral is the Bochner integral for the `L²`
operator norm. -/
theorem matrixPathIntegral_eq_integral {γ : ℝ → ℂ} {a b : ℝ} (h : IsPiecewiseC1 γ a b)
    {F : ℂ → Matrix ι ι ℂ} (hF : ContinuousOn (fun t => F (γ t)) (Icc a b)) :
    matrixPathIntegral γ a b F = ∫ t in a..b, deriv γ t • F (γ t) := by
  have hr := h.reg
  have hi : IntervalIntegrable (fun t => deriv γ t • F (γ t)) volume a b :=
    hr.intble.smul_continuousOn (by rwa [uIcc_of_le hr.le])
  ext i j
  have := (entryCLM i j).intervalIntegral_comp_comm hi
  rw [entryCLM_apply] at this
  rw [← this]
  simp only [matrixPathIntegral, Matrix.of_apply, pathIntegral]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp [entryCLM_apply, mul_comm]

/-- ALL23's integrand `(i(1 + ω))⁻¹ e^{-iH - ωL}` is entrywise analytic away from `ω = -1`. -/
theorem all23_integrand (H L : Matrix ι ι ℂ) :
    EntrywiseAnalyticOn
      (fun ω : ℂ => (Complex.I * (1 + ω))⁻¹ • NormedSpace.exp (-(Complex.I • H) - ω • L))
      {(-1 : ℂ)}ᶜ := by
  refine EntrywiseAnalyticOn.of_differentiableOn isOpen_compl_singleton ?_
  have h1 : Differentiable ℂ fun ω : ℂ => NormedSpace.exp (-(Complex.I • H) - ω • L) := fun ω =>
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp ω
      ((differentiableAt_const _).sub (differentiableAt_id.smul_const L))
  have h2 : DifferentiableOn ℂ (fun ω : ℂ => (Complex.I * (1 + ω))⁻¹) {(-1 : ℂ)}ᶜ := fun ω hω => by
    have hne : Complex.I * (1 + ω) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero fun e => hω ?_
      simpa [eq_neg_iff_add_eq_zero, add_comm] using e
    exact (((differentiableAt_const _).mul
      ((differentiableAt_const _).add differentiableAt_id)).inv hne).differentiableWithinAt
  exact h2.smul h1.differentiableOn

/-- ALL23 (S3) for each `R`, on ALL23's integrand. `L ≻ 0` plays no part in this step; it enters in
(S5)–(S6), which are `lchs`'s. -/
theorem all23_S3 (H L : Matrix ι ι ℂ) {R : ℝ} (hR : 0 < R) :
    matrixPathIntegral (fun t : ℝ => (t : ℂ) * Complex.I) (-R) R
        (fun ω : ℂ => (Complex.I * (1 + ω))⁻¹ • NormedSpace.exp (-(Complex.I • H) - ω • L)) =
      matrixPathIntegral (circleMap 0 R) (-(Real.pi / 2)) (Real.pi / 2)
        (fun ω : ℂ => (Complex.I * (1 + ω))⁻¹ • NormedSpace.exp (-(Complex.I • H) - ω • L)) := by
  refine halfDisc _ isOpen_compl_singleton _ (all23_integrand H L) R hR ?_
  rintro z ⟨hz, _⟩ e
  rw [mem_singleton_iff] at e
  rw [e] at hz
  norm_num at hz

variable {H : Matrix ι ι ℂ}

/-- The block's formula at `f = 1`: `(2πi)⁻¹ ∮ (z - H)⁻¹ dz = 1`. -/
theorem circle_one (hH : H.IsHermitian) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hb : ∀ j, (hH.eigenvalues j : ℂ) ∈ Metric.ball c R) :
    resolventIntegral H (circleMap c R) 0 (2 * Real.pi) (fun _ => 1) = 1 := by
  rw [← circleFormula H hH univ isOpen_univ _ analyticOnNhd_const c R hR (subset_univ _) hb,
    hermFun_one]

/-- The block's formula at `f = id`: `(2πi)⁻¹ ∮ z (z - H)⁻¹ dz = H`. -/
theorem circle_id (hH : H.IsHermitian) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hb : ∀ j, (hH.eigenvalues j : ℂ) ∈ Metric.ball c R) :
    resolventIntegral H (circleMap c R) 0 (2 * Real.pi) (fun z => z) = H := by
  rw [← circleFormula H hH univ isOpen_univ _ analyticOnNhd_id c R hR (subset_univ _) hb, hermFun_id]

/-- When every winding number is `0` or `1`, the winding function of `H` is idempotent: the first
half of `riesz`. -/
theorem residue_idempotent (hH : H.IsHermitian) {w : ℂ → ℂ}
    (hw : ∀ j, w (hH.eigenvalues j : ℂ) = 0 ∨ w (hH.eigenvalues j : ℂ) = 1) :
    hermFun hH w * hermFun hH w = hermFun hH w := by
  rw [hermFun_mul]
  refine hermFun_congr hH fun j => ?_
  rcases hw j with h | h <;> simp [h]

/-- `hermFun` is Mathlib's continuous functional calculus, applied to the real and imaginary parts
of `g` on `ℝ`. So it depends on `H` and `g` only, not on an eigenbasis. -/
theorem hermFun_eq_cfc (hH : H.IsHermitian) (g : ℂ → ℂ) :
    hermFun hH g = (cfc (fun x : ℝ => (g x).re) H : Matrix ι ι ℂ) +
      Complex.I • (cfc (fun x : ℝ => (g x).im) H : Matrix ι ι ℂ) := by
  rw [Matrix.IsHermitian.cfc_eq hH, Matrix.IsHermitian.cfc_eq hH]
  simp only [Matrix.IsHermitian.cfc, hermFun, Unitary.conjStarAlgAut_apply]
  have hd : Matrix.diagonal (fun j => g (hH.eigenvalues j : ℂ)) =
      Matrix.diagonal (RCLike.ofReal ∘ (fun x : ℝ => (g x).re) ∘ hH.eigenvalues) +
        Complex.I • Matrix.diagonal (RCLike.ofReal ∘ (fun x : ℝ => (g x).im) ∘ hH.eigenvalues) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_comm Complex.I, Complex.re_add_im]
    · simp [hij]
  rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

end QCertBench.CAUCHY
