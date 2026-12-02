import QCertBench.RIESZ.Main
import QCertBench.CAUCHY.Sanity

/-!
# RIESZ: differentiating the integral through the resolvent, for `adiabatic`

Not part of the frozen statement. JRS07 (arXiv:quant-ph/0603175v3), Lemma 6, first line:
`Ṗ = -d/ds (2πi)⁻¹ ∮ R_z dz = (2πi)⁻¹ ∮ R_z Ḣ R_z dz`, with `R_z = (H - z)⁻¹`. That claim belongs to
block `adiabatic`; this module proves it along a fixed loop, so that item can import it:
* `exists_resolvent_bound`: on a compact set off the spectrum, the resolvent stays defined and
  bounded for all `A` near `A₀`;
* `hasFDerivAt_resolventPath`: the derivative of `A ↦ ∫ γ'(t) (A - γ(t))⁻¹ dt`;
* `hasDerivAt_rieszIntegral`: Lemma 6's formula, for `H` differentiable at the one point `s₀` and a
  piecewise `C¹` path off the spectrum of `H s₀`.

It does not say that the integral at `s` is a spectral projection of `H s`: that needs `Encircles`
at `s`, which for a circle holds as soon as the circle avoids the spectrum of `H s`
(`windingNumber_circle`, `windingNumber_circle_outside`). Norms are the `L²` operator norm.
-/

namespace QCertBench.RIESZ

open QCertBench.CAUCHY Set Matrix MeasureTheory Filter ContinuousLinearMap
open scoped Topology Interval Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℂ _

/-- A point off the loop is off the spectrum: `H - γ(t)` is invertible on an encircling loop. -/
theorem Encircles.isUnit {H : Matrix ι ι ℂ} {hH : H.IsHermitian} {γ : ℝ → ℂ} {a b : ℝ} {S : Set ℝ}
    (h : Encircles hH γ a b S) {t : ℝ} (ht : t ∈ Icc a b) : IsUnit (H - γ t • (1 : Matrix ι ι ℂ)) := by
  have hz := h.avoids t ht
  have hinv : (γ t • (1 : Matrix ι ι ℂ) - H) * hermFun hH (fun u => (γ t - u)⁻¹) = 1 := by
    rw [hermFun_sub_id hH, hermFun_mul, ← hermFun_one hH]
    exact hermFun_congr hH fun j => mul_inv_cancel₀ (sub_ne_zero.2 (hz j))
  have hu : IsUnit (γ t • (1 : Matrix ι ι ℂ) - H) := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hinv)
  have e : H - γ t • (1 : Matrix ι ι ℂ) = -(γ t • (1 : Matrix ι ι ℂ) - H) := by abel
  rw [e]
  exact hu.neg

theorem exists_resolvent_bound {A₀ : Matrix ι ι ℂ} {C : Set ℂ} (hC : IsCompact C)
    (h : ∀ z ∈ C, IsUnit (A₀ - z • (1 : Matrix ι ι ℂ))) :
    ∃ r > 0, ∃ M : ℝ, ∀ A : Matrix ι ι ℂ, dist A A₀ < r → ∀ z ∈ C,
      IsUnit (A - z • (1 : Matrix ι ι ℂ)) ∧ ‖(A - z • (1 : Matrix ι ι ℂ))⁻¹‖ ≤ M := by
  let g : Matrix ι ι ℂ × ℂ → Matrix ι ι ℂ := fun p => p.1 - p.2 • (1 : Matrix ι ι ℂ)
  have hg : Continuous g := continuous_fst.sub (continuous_snd.smul continuous_const)
  have hcont : ContinuousOn (fun z : ℂ => ‖Ring.inverse (A₀ - z • (1 : Matrix ι ι ℂ))‖) C := by
    intro z hz
    obtain ⟨u, hu⟩ := h z hz
    have h1 := NormedRing.inverse_continuousAt u
    rw [hu] at h1
    have h2 : ContinuousAt (fun z : ℂ => A₀ - z • (1 : Matrix ι ι ℂ)) z :=
      (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt
    exact (ContinuousAt.comp (f := fun z : ℂ => A₀ - z • (1 : Matrix ι ι ℂ)) h1 h2).norm.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hC.exists_bound_of_continuousOn hcont
  let W : Set (Matrix ι ι ℂ × ℂ) := {p | IsUnit (g p) ∧ ‖Ring.inverse (g p)‖ < M₀ + 1}
  have hW : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨hu, hlt⟩
    have hopen := Units.isOpen.mem_nhds hu
    obtain ⟨u, hu'⟩ := hu
    have h1 := NormedRing.inverse_continuousAt u
    rw [hu'] at h1
    have hca : ContinuousAt (fun q => ‖Ring.inverse (g q)‖) p :=
      (ContinuousAt.comp (f := g) h1 hg.continuousAt).norm
    filter_upwards [hg.continuousAt.eventually hopen, hca.eventually (gt_mem_nhds hlt)] with q h1 h2
    exact ⟨h1, h2⟩
  have hsub : ({A₀} : Set (Matrix ι ι ℂ)) ×ˢ C ⊆ W := by
    rintro ⟨A, z⟩ ⟨hA, hz⟩
    obtain rfl : A = A₀ := hA
    refine ⟨h z hz, ?_⟩
    have := hM₀ z hz
    simp only [norm_norm] at this
    exact lt_of_le_of_lt this (lt_add_one _)
  obtain ⟨u, v, hu, -, hsu, htv, huv⟩ := generalized_tube_lemma isCompact_singleton hC hW hsub
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hu A₀ (hsu rfl)
  refine ⟨r, hr, M₀ + 1, fun A hA z hz => ?_⟩
  have hmem : (A, z) ∈ W := huv (mk_mem_prod (hball hA) (htv hz))
  refine ⟨hmem.1, ?_⟩
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact hmem.2.le

theorem hasFDerivAt_inverse_of_isUnit {x : Matrix ι ι ℂ} (hx : IsUnit x) :
    HasFDerivAt (𝕜 := ℝ) Ring.inverse
      (-mulLeftRight ℝ (Matrix ι ι ℂ) (Ring.inverse x) (Ring.inverse x)) x := by
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit]
  exact hasFDerivAt_ringInverse u

theorem continuousOn_resolvent {A : Matrix ι ι ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (h : ∀ t ∈ Icc a b, IsUnit (A - γ t • (1 : Matrix ι ι ℂ))) :
    ContinuousOn (fun t => Ring.inverse (A - γ t • (1 : Matrix ι ι ℂ))) (Icc a b) := by
  intro t ht
  obtain ⟨u, hu⟩ := h t ht
  have h1 := NormedRing.inverse_continuousAt u
  rw [hu] at h1
  have h2 : ContinuousWithinAt (fun t => A - γ t • (1 : Matrix ι ι ℂ)) (Icc a b) t :=
    continuousWithinAt_const.sub ((hγ t ht).smul continuousWithinAt_const)
  exact ContinuousAt.comp_continuousWithinAt
    (g := Ring.inverse) (f := fun t => A - γ t • (1 : Matrix ι ι ℂ)) h1 h2

/-- The derivative of `A ↦ ∫ γ'(t) (A - γ(t))⁻¹ dt`, by differentiating under the integral. -/
theorem hasFDerivAt_resolventPath {A₀ : Matrix ι ι ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsPiecewiseC1 γ a b) (h : ∀ t ∈ Icc a b, IsUnit (A₀ - γ t • (1 : Matrix ι ι ℂ))) :
    HasFDerivAt (𝕜 := ℝ)
      (fun A : Matrix ι ι ℂ => ∫ t in a..b, deriv γ t • Ring.inverse (A - γ t • (1 : Matrix ι ι ℂ)))
      (∫ t in a..b, deriv γ t • (-mulLeftRight ℝ (Matrix ι ι ℂ)
        (Ring.inverse (A₀ - γ t • (1 : Matrix ι ι ℂ))) (Ring.inverse (A₀ - γ t • (1 : Matrix ι ι ℂ)))))
      A₀ := by
  have hr := hγ.reg
  have hC : IsCompact (γ '' Icc a b) := isCompact_Icc.image_of_continuousOn hr.cont
  obtain ⟨r, hr0, M, hM⟩ := exists_resolvent_bound hC (fun z ⟨t, ht, e⟩ => e ▸ h t ht)
  have hunit : ∀ A : Matrix ι ι ℂ, A ∈ Metric.ball A₀ r → ∀ t ∈ Icc a b,
      IsUnit (A - γ t • (1 : Matrix ι ι ℂ)) := fun A hA t ht => (hM A hA _ ⟨t, ht, rfl⟩).1
  have hbd : ∀ A : Matrix ι ι ℂ, A ∈ Metric.ball A₀ r → ∀ t ∈ Icc a b,
      ‖Ring.inverse (A - γ t • (1 : Matrix ι ι ℂ))‖ ≤ M := fun A hA t ht => by
    rw [← Matrix.nonsing_inv_eq_ringInverse]
    exact (hM A hA _ ⟨t, ht, rfl⟩).2
  have hIoc : Ι a b = Ioc a b := uIoc_of_le hr.le
  have hsub : ∀ t ∈ Ι a b, t ∈ Icc a b := fun t ht => Ioc_subset_Icc_self (hIoc ▸ ht)
  have hint : ∀ A : Matrix ι ι ℂ, A ∈ Metric.ball A₀ r → IntervalIntegrable
      (fun t => deriv γ t • Ring.inverse (A - γ t • (1 : Matrix ι ι ℂ))) volume a b := fun A hA =>
    hr.intble.smul_continuousOn (by
      rw [uIcc_of_le hr.le]
      exact continuousOn_resolvent hr.cont (hunit A hA))
  have h0 : A₀ ∈ Metric.ball A₀ r := Metric.mem_ball_self hr0
  have hc := continuousOn_resolvent hr.cont (hunit A₀ h0)
  have hcL : ContinuousOn (fun t => -mulLeftRight ℝ (Matrix ι ι ℂ)
      (Ring.inverse (A₀ - γ t • (1 : Matrix ι ι ℂ)))
      (Ring.inverse (A₀ - γ t • (1 : Matrix ι ι ℂ)))) (Icc a b) :=
    (((mulLeftRight ℝ (Matrix ι ι ℂ)).continuous.comp_continuousOn hc).clm_apply hc).neg
  have hint' : IntervalIntegrable (fun t => deriv γ t • (-mulLeftRight ℝ (Matrix ι ι ℂ)
      (Ring.inverse (A₀ - γ t • (1 : Matrix ι ι ℂ)))
      (Ring.inverse (A₀ - γ t • (1 : Matrix ι ι ℂ))))) volume a b :=
    hr.intble.smul_continuousOn (by rwa [uIcc_of_le hr.le])
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun A t => deriv γ t • Ring.inverse (A - γ t • (1 : Matrix ι ι ℂ)))
    (F' := fun A t => deriv γ t • (-mulLeftRight ℝ (Matrix ι ι ℂ)
      (Ring.inverse (A - γ t • (1 : Matrix ι ι ℂ))) (Ring.inverse (A - γ t • (1 : Matrix ι ι ℂ)))))
    (bound := fun t => ‖deriv γ t‖ * (M * M)) (Metric.ball_mem_nhds A₀ hr0) ?_ (hint A₀ h0) ?_ ?_ ?_ ?_
  · filter_upwards [Metric.ball_mem_nhds A₀ hr0] with A hA
    rw [hIoc]
    exact (hint A hA).1.aestronglyMeasurable
  · rw [hIoc]
    exact hint'.1.aestronglyMeasurable
  · refine Eventually.of_forall fun t ht A hA => ?_
    have hle := hbd A hA t (hsub t ht)
    rw [norm_smul, norm_neg]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (opNorm_mulLeftRight_apply_apply_le ℝ (Matrix ι ι ℂ) _ _).trans
      (mul_le_mul hle hle (norm_nonneg _) ((norm_nonneg _).trans hle))
  · exact hr.intble.norm.mul_const _
  · refine Eventually.of_forall fun t ht A hA => ?_
    have h1 := hasFDerivAt_inverse_of_isUnit (hunit A hA t (hsub t ht))
    have h2 : HasFDerivAt (𝕜 := ℝ) (fun A : Matrix ι ι ℂ => A - γ t • (1 : Matrix ι ι ℂ))
        (ContinuousLinearMap.id ℝ (Matrix ι ι ℂ)) A := (hasFDerivAt_id A).sub_const _
    have h3 := (h1.comp A h2).const_smul (deriv γ t)
    exact h3.congr_fderiv (by rw [ContinuousLinearMap.comp_id])

/-- JRS07 Lemma 6, first line, along a fixed path: if `H` is differentiable at `s₀` and the path
avoids the spectrum of `H s₀`, then `-(2πi)⁻¹ ∮ (H(s) - z)⁻¹ dz` has the derivative
`(2πi)⁻¹ ∮ (H(s₀) - z)⁻¹ Ḣ (H(s₀) - z)⁻¹ dz` at `s₀`. -/
theorem hasDerivAt_rieszIntegral {H : ℝ → Matrix ι ι ℂ} {H' : Matrix ι ι ℂ} {s₀ : ℝ}
    (hd : HasDerivAt H H' s₀) {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseC1 γ a b)
    (h : ∀ t ∈ Icc a b, IsUnit (H s₀ - γ t • (1 : Matrix ι ι ℂ))) :
    HasDerivAt (fun s => rieszIntegral (H s) γ a b)
      ((2 * Real.pi * Complex.I)⁻¹ • matrixPathIntegral γ a b fun z =>
        (H s₀ - z • (1 : Matrix ι ι ℂ))⁻¹ * H' * (H s₀ - z • (1 : Matrix ι ι ℂ))⁻¹) s₀ := by
  have hr := hγ.reg
  have hC : IsCompact (γ '' Icc a b) := isCompact_Icc.image_of_continuousOn hr.cont
  obtain ⟨r, hr0, M, hM⟩ := exists_resolvent_bound hC (fun z ⟨t, ht, e⟩ => e ▸ h t ht)
  have hnear : ∀ᶠ s in 𝓝 s₀, dist (H s) (H s₀) < r :=
    Metric.continuousAt_iff'.1 hd.continuousAt r hr0
  -- For `s` near `s₀`, the entrywise integral is the Bochner integral.
  have hentry : ∀ A : Matrix ι ι ℂ, (∀ t ∈ Icc a b, IsUnit (A - γ t • (1 : Matrix ι ι ℂ))) →
      rieszIntegral A γ a b = -(2 * Real.pi * Complex.I)⁻¹ •
        ∫ t in a..b, deriv γ t • Ring.inverse (A - γ t • (1 : Matrix ι ι ℂ)) := fun A hA => by
    rw [rieszIntegral, matrixPathIntegral_eq_integral hγ (F := fun z => (A - z • 1)⁻¹)]
    · simp only [Matrix.nonsing_inv_eq_ringInverse]
    · simpa only [Matrix.nonsing_inv_eq_ringInverse] using continuousOn_resolvent hr.cont hA
  have hG := (hasFDerivAt_resolventPath hγ h).comp_hasDerivAt s₀ hd
  have hc := continuousOn_resolvent hr.cont h
  have hcL : ContinuousOn (fun t => -mulLeftRight ℝ (Matrix ι ι ℂ)
      (Ring.inverse (H s₀ - γ t • (1 : Matrix ι ι ℂ)))
      (Ring.inverse (H s₀ - γ t • (1 : Matrix ι ι ℂ)))) (Icc a b) :=
    (((mulLeftRight ℝ (Matrix ι ι ℂ)).continuous.comp_continuousOn hc).clm_apply hc).neg
  have hint' : IntervalIntegrable (fun t => deriv γ t • (-mulLeftRight ℝ (Matrix ι ι ℂ)
      (Ring.inverse (H s₀ - γ t • (1 : Matrix ι ι ℂ)))
      (Ring.inverse (H s₀ - γ t • (1 : Matrix ι ι ℂ))))) volume a b :=
    hr.intble.smul_continuousOn (by rwa [uIcc_of_le hr.le])
  have hsand : ContinuousOn (fun t => (H s₀ - γ t • (1 : Matrix ι ι ℂ))⁻¹ * H' *
      (H s₀ - γ t • (1 : Matrix ι ι ℂ))⁻¹) (Icc a b) := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (hc.mul continuousOn_const).mul hc
  have hderiv : (∫ t in a..b, deriv γ t • (-mulLeftRight ℝ (Matrix ι ι ℂ)
        (Ring.inverse (H s₀ - γ t • (1 : Matrix ι ι ℂ)))
        (Ring.inverse (H s₀ - γ t • (1 : Matrix ι ι ℂ))))) H' =
      -matrixPathIntegral γ a b fun z =>
        (H s₀ - z • (1 : Matrix ι ι ℂ))⁻¹ * H' * (H s₀ - z • (1 : Matrix ι ι ℂ))⁻¹ := by
    rw [ContinuousLinearMap.intervalIntegral_apply hint',
      matrixPathIntegral_eq_integral hγ hsand, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [Matrix.nonsing_inv_eq_ringInverse, mulLeftRight_apply]
  have hfinal := (hG.const_smul (-(2 * Real.pi * Complex.I)⁻¹ : ℂ)).congr_deriv
    (g' := (2 * Real.pi * Complex.I)⁻¹ • matrixPathIntegral γ a b fun z =>
      (H s₀ - z • (1 : Matrix ι ι ℂ))⁻¹ * H' * (H s₀ - z • (1 : Matrix ι ι ℂ))⁻¹)
    (by rw [hderiv, smul_neg, neg_smul, neg_neg])
  refine hfinal.congr_of_eventuallyEq ?_
  filter_upwards [hnear] with s hs
  exact hentry (H s) fun t ht => (hM (H s) hs _ ⟨t, ht, rfl⟩).1

end QCertBench.RIESZ
