import QCertBench.DISCADIAB.RayReal

/-!
# DISCADIAB: complex integrals along a ray

For points `x, y` of the unit circle off the ray `{r e^{iθ} : r ≥ 0}`,
`∫₀^∞ e^{iθ} dr / ((x − r e^{iθ})(y − r e^{iθ}))` is computed through a logarithm. These are the
scalar pieces of CAS22's contour integrals (19), (38), (B2): the contour `Γ_T(s, k, a)` of App. B is
two rays closed by an arc whose contribution vanishes as `a → ∞`.
-/

namespace QCertBench.DISCADIAB

open MeasureTheory Set Filter Topology Complex

/-! ### Distance from a point of the unit circle to a ray -/

/-- `‖e^{iφ} − r e^{iθ}‖² = (r − cos(φ − θ))² + sin²(φ − θ)`. -/
theorem norm_sq_exp_sub_ray (φ θ r : ℝ) :
    ‖exp (φ * I) - (r : ℂ) * exp (θ * I)‖ ^ 2 =
      qd (Real.cos (φ - θ)) (Real.sin (φ - θ)) r := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
  unfold qd
  rw [Real.cos_sub, Real.sin_sub]
  linear_combination (r ^ 2 - (Real.sin φ ^ 2 + Real.cos φ ^ 2)) * Real.sin_sq_add_cos_sq θ

/-- Farther in angle means farther in distance: if `cos t ≤ cos α` then
`(r − cos α)² + sin² α ≤ (r − cos t)² + sin² t` for `r ≥ 0`. -/
theorem qd_angle_le {r t α : ℝ} (hr : 0 ≤ r) (h : Real.cos t ≤ Real.cos α) :
    qd (Real.cos α) (Real.sin α) r ≤ qd (Real.cos t) (Real.sin t) r := by
  unfold qd
  nlinarith [Real.sin_sq_add_cos_sq t, Real.sin_sq_add_cos_sq α]

/-- `cos t ≤ cos δ` for `t ∈ [δ, 2π − δ]`, `0 ≤ δ ≤ π`. -/
theorem cos_le_of_mem {t δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ t) (h2 : t ≤ 2 * Real.pi - δ) :
    Real.cos t ≤ Real.cos δ := by
  rcases le_total t Real.pi with ht | ht
  · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 ht h1
  · have : Real.cos t = Real.cos (2 * Real.pi - t) := by
      rw [Real.cos_two_pi_sub]
    rw [this]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)

/-- `cos t ≤ cos δ` for `t ∈ [−(2π − δ), −δ]`. -/
theorem cos_le_of_mem_neg {t δ : ℝ} (h0 : 0 ≤ δ) (h1 : -(2 * Real.pi - δ) ≤ t) (h2 : t ≤ -δ) :
    Real.cos t ≤ Real.cos δ := by
  rw [← Real.cos_neg t]
  exact cos_le_of_mem h0 (by linarith) (by linarith)

/-! ### Integrability by domination -/

theorem integrableOn_Ioi_of_le {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : IntegrableOn g (Ioi 0))
    (h : ∀ r ∈ Ioi (0 : ℝ), ‖f r‖ ≤ g r) : IntegrableOn f (Ioi 0) :=
  Integrable.mono' hg ((hf.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi h)

/-! ### The logarithmic antiderivative -/

theorem ofReal_sub_mem_slitPlane {a : ℂ} (ha : -a ∈ slitPlane) {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) - a ∈ slitPlane := by
  rw [mem_slitPlane_iff] at ha ⊢
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, zero_sub, neg_re, neg_im] at ha ⊢
  rcases ha with h | h
  · left; linarith
  · right; exact h

theorem tendsto_one_sub_div (b : ℂ) :
    Tendsto (fun r : ℝ => (1 : ℂ) - b / r) atTop (𝓝 1) := by
  have h0 : Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    rw [ofReal_zero] at this
    exact this
  have h1 := (h0.const_mul b).const_sub (1 : ℂ)
  simp only [mul_zero, sub_zero] at h1
  refine h1.congr fun r => ?_
  rw [ofReal_inv, div_eq_mul_inv]

/-- `log(r − b) − log(r − a) → 0` as `r → ∞`. -/
theorem tendsto_log_sub_log {a b : ℂ} (ha : -a ∈ slitPlane) (hb : -b ∈ slitPlane) :
    Tendsto (fun r : ℝ => log ((r : ℂ) - b) - log ((r : ℂ) - a)) atTop (𝓝 0) := by
  have key : ∀ᶠ r : ℝ in atTop, log ((r : ℂ) - b) - log ((r : ℂ) - a) =
      log (1 - b / r) - log (1 - a / r) := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    have e : ∀ c : ℂ, -c ∈ slitPlane → log ((r : ℂ) - c) = (Real.log r : ℂ) + log (1 - c / r) := by
      intro c hc
      have hne : (1 : ℂ) - c / r ≠ 0 := by
        intro h0
        have : (r : ℂ) - c = r * (1 - c / r) := by field_simp
        exact slitPlane_ne_zero (ofReal_sub_mem_slitPlane hc hr.le) (by rw [this, h0, mul_zero])
      rw [← log_ofReal_mul hr hne]
      congr 1
      field_simp
    rw [e b hb, e a ha]
    ring
  refine Tendsto.congr' (EventuallyEq.symm key) ?_
  have hc : ContinuousAt log 1 := continuousAt_clog (by simp [mem_slitPlane_iff])
  have h1 := (hc.tendsto.comp (tendsto_one_sub_div b)).sub (hc.tendsto.comp (tendsto_one_sub_div a))
  simpa using h1

/-- `∫₀^∞ E dr / ((aE − rE)(bE − rE)) = (log(−a) − log(−b))/(bE − aE)` for `a ≠ b` off `[0, ∞)`. -/
theorem integral_pair {E a b : ℂ} (hE : E ≠ 0) (ha : -a ∈ slitPlane) (hb : -b ∈ slitPlane)
    (hab : a ≠ b)
    (hint : IntegrableOn (fun r : ℝ => E / ((a * E - r * E) * (b * E - r * E))) (Ioi 0)) :
    ∫ r in Ioi (0 : ℝ), E / ((a * E - r * E) * (b * E - r * E)) =
      (log (-a) - log (-b)) / (b * E - a * E) := by
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt
      (fun r : ℝ => (log ((r : ℂ) - b) - log ((r : ℂ) - a)) / (b * E - a * E))
      (E / ((a * E - r * E) * (b * E - r * E))) r := by
    intro r hr
    have hra := ofReal_sub_mem_slitPlane ha (mem_Ici.mp hr)
    have hrb := ofReal_sub_mem_slitPlane hb (mem_Ici.mp hr)
    have da := (((hasDerivAt_id r).ofReal_comp).sub_const a).clog_real hra
    have db := (((hasDerivAt_id r).ofReal_comp).sub_const b).clog_real hrb
    convert (db.sub da).div_const (b * E - a * E) using 1
    · rfl
    have h1 : (r : ℂ) - a ≠ 0 := slitPlane_ne_zero hra
    have h2 : (r : ℂ) - b ≠ 0 := slitPlane_ne_zero hrb
    have h3 : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have h4 : a * E - r * E ≠ 0 := by
      rw [← sub_mul]; exact mul_ne_zero (fun h => h1 (by linear_combination -h)) hE
    have h5 : b * E - r * E ≠ 0 := by
      rw [← sub_mul]; exact mul_ne_zero (fun h => h2 (by linear_combination -h)) hE
    have h6 : b * E - a * E ≠ 0 := by rw [← sub_mul]; exact mul_ne_zero h3 hE
    rw [show a * E - (r : ℂ) * E = -(E * ((r : ℂ) - a)) by ring,
      show b * E - (r : ℂ) * E = -(E * ((r : ℂ) - b)) by ring,
      show b * E - a * E = E * (b - a) by ring]
    simp only [id, ofReal_one]
    field_simp
    ring
  have hlim : Tendsto (fun r : ℝ => (log ((r : ℂ) - b) - log ((r : ℂ) - a)) / (b * E - a * E))
      atTop (𝓝 0) := by
    simpa using (tendsto_log_sub_log ha hb).div_const (b * E - a * E)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  simp only [ofReal_zero, zero_sub]
  ring

/-- `∫₀^∞ E dr / ((aE − rE)(aE − rE)) = −1/(aE)` for `a` off `[0, ∞)`. -/
theorem integral_pair_self {E a : ℂ} (hE : E ≠ 0) (ha : -a ∈ slitPlane)
    (hint : IntegrableOn (fun r : ℝ => E / ((a * E - r * E) * (a * E - r * E))) (Ioi 0)) :
    ∫ r in Ioi (0 : ℝ), E / ((a * E - r * E) * (a * E - r * E)) = -(1 / (a * E)) := by
  have hne : ∀ r : ℝ, 0 ≤ r → a * E - r * E ≠ 0 := by
    intro r hr
    have h1 : (r : ℂ) - a ≠ 0 := slitPlane_ne_zero (ofReal_sub_mem_slitPlane ha hr)
    rw [← sub_mul]; exact mul_ne_zero (fun h => h1 (by linear_combination -h)) hE
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun r : ℝ => 1 / (a * E - r * E))
      (E / ((a * E - r * E) * (a * E - r * E))) r := by
    intro r hr
    have h0 := hne r (mem_Ici.mp hr)
    have d : HasDerivAt (fun r : ℝ => a * E - (r : ℂ) * E) (-E) r := by
      have := ((hasDerivAt_id r).ofReal_comp.mul_const E).const_sub (a * E)
      simpa using this
    convert (hasDerivAt_const r (1 : ℂ)).div d h0 using 1
    rw [sq]; ring
  have hlim : Tendsto (fun r : ℝ => 1 / (a * E - r * E)) atTop (𝓝 0) := by
    -- `1/(aE − rE) = −E⁻¹ r⁻¹ (1 − a/r)⁻¹`
    have h0 : Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      have := (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
      rw [ofReal_zero] at this
      exact this
    have h1 := (tendsto_one_sub_div a).inv₀ one_ne_zero
    have h2 := (h0.mul h1).const_mul (-E⁻¹)
    simp only [mul_zero, zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    have h3 : (1 : ℂ) - a / r ≠ 0 := by
      intro h
      apply hne r hr.le
      have : a * E - r * E = -(r * (1 - a / r) * E) := by field_simp; ring
      rw [this, h]; simp
    rw [ofReal_inv]
    field_simp
    rw [← neg_sub (r : ℂ) a, one_div_neg_eq_neg_one_div]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  simp

end QCertBench.DISCADIAB
