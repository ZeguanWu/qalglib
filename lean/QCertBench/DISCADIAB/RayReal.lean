import Mathlib

/-!
# DISCADIAB: the real integrals along a ray (CAS22 (B5)–(B8))

Along a ray at angular distance `≥ α` from every eigenvalue on the unit circle, the distance to an
eigenvalue is at least `√((r − cos α)² + sin² α)` at radius `r`. CAS22 App. B integrate the
resulting bounds over `r ∈ (0, ∞)`:
* `∫₀^∞ dr/((r − cos α)² + sin² α) = (π − α)/sin α ≤ π/α` for `0 < α ≤ π/2` ((B6), (B11));
* `∫₀^∞ dr/((r − cos α)² + sin² α)^{3/2} = 1/(1 − cos α)` ((B8)).
-/

namespace QCertBench.DISCADIAB

open MeasureTheory Set Filter Topology Real

/-- The square of the distance on the ray, `(r − c)² + s²`, written `q`. -/
noncomputable def qd (c s r : ℝ) : ℝ := (r - c) ^ 2 + s ^ 2

theorem qd_pos (c : ℝ) {s : ℝ} (hs : 0 < s) (r : ℝ) : 0 < qd c s r := by
  unfold qd; positivity

theorem qd_ge (c s r : ℝ) : s ^ 2 ≤ qd c s r := by
  unfold qd; nlinarith [sq_nonneg (r - c)]

/-- The antiderivative `arctan((r − c)/s)/s`. -/
theorem hasDerivAt_arctan_div (c : ℝ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    HasDerivAt (fun r => arctan ((r - c) / s) / s) (1 / qd c s r) r := by
  have h := (((hasDerivAt_id r).sub_const c).div_const s).arctan.div_const s
  convert h using 1
  · rfl
  have hq := qd_pos c hs r
  simp only [id]
  unfold qd at hq ⊢
  field_simp
  ring

theorem tendsto_arctan_div (c : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun r => arctan ((r - c) / s) / s) atTop (𝓝 (π / 2 / s)) := by
  have h0 : Tendsto (fun r : ℝ => r - c) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b + c, fun r hr => by linarith⟩
  have h1 : Tendsto (fun r : ℝ => (r - c) / s) atTop atTop := h0.atTop_div_const hs
  exact ((tendsto_nhdsWithin_iff.mp (tendsto_arctan_atTop.comp h1)).1).div_const s

theorem integrableOn_inv_qd (c : ℝ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun r => 1 / qd c s r) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun r _ => hasDerivAt_arctan_div c hs r)
    (fun r _ => (one_div_pos.mpr (qd_pos c hs r)).le) (tendsto_arctan_div c hs)

theorem integral_inv_qd (c : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ r in Ioi (0 : ℝ), 1 / qd c s r = (π / 2 + arctan (c / s)) / s := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hasDerivAt_arctan_div c hs r)
    (integrableOn_inv_qd c hs) (tendsto_arctan_div c hs)]
  rw [zero_sub, neg_div, arctan_neg]
  ring

/-- `arctan(cot α) = π/2 − α` for `0 < α < π`. -/
theorem arctan_cos_div_sin {α : ℝ} (h0 : 0 < α) (hπ : α < π) :
    arctan (cos α / sin α) = π / 2 - α := by
  have : cos α / sin α = tan (π / 2 - α) := by
    rw [tan_pi_div_two_sub, tan_eq_sin_div_cos, inv_div]
  rw [this, arctan_tan] <;> linarith

/-- CAS22 (B6), (B11): `∫₀^∞ dr/((r − cos α)² + sin² α) = (π − α)/sin α`. -/
theorem integral_inv_qd_angle {α : ℝ} (h0 : 0 < α) (hπ : α < π) :
    ∫ r in Ioi (0 : ℝ), 1 / qd (cos α) (sin α) r = (π - α) / sin α := by
  rw [integral_inv_qd _ (sin_pos_of_pos_of_lt_pi h0 hπ), arctan_cos_div_sin h0 hπ]
  ring

/-- CAS22 (B6): `(π − x)/sin x ≤ π/x` for `0 < x ≤ π/2`. -/
theorem pi_sub_div_sin_le {x : ℝ} (h0 : 0 < x) (h1 : x ≤ π / 2) : (π - x) / sin x ≤ π / x := by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  rw [div_le_div_iff₀ hs h0]
  have hsin := sin_gt_sub_cube h0
  have hπ := pi_lt_d2
  -- `x(π − x) ≤ π sin x` from `sin x > x − x³/6` and `x ≤ π/2 ≤ 6/π`
  have hx : π * x ≤ 6 := by nlinarith [pi_pos]
  nlinarith [sq_nonneg x, mul_pos h0 h0, pi_pos]

/-! ### The `3/2` power -/

/-- The antiderivative `(r − c)/(s² √q)` of `1/(q √q)`. -/
theorem hasDerivAt_three_halves (c : ℝ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    HasDerivAt (fun r => (r - c) / (s ^ 2 * √(qd c s r)))
      (1 / (qd c s r * √(qd c s r))) r := by
  have hq := qd_pos c hs r
  have hsq : 0 < √(qd c s r) := sqrt_pos.mpr hq
  have hdq : HasDerivAt (fun r => qd c s r) (2 * (r - c)) r := by
    have := ((hasDerivAt_id r).sub_const c).pow 2 |>.add_const (s ^ 2)
    convert this using 1
    · rfl
    · simp
  have hds := hdq.sqrt hq.ne'
  have h := ((hasDerivAt_id r).sub_const c).div (hds.const_mul (s ^ 2))
    (by positivity)
  convert h using 1
  · rfl
  have ht2 : √(qd c s r) ^ 2 = (r - c) ^ 2 + s ^ 2 := by rw [sq_sqrt hq.le]; rfl
  simp only [id]
  generalize hT : √(qd c s r) = t at hsq ht2 ⊢
  have hqt : qd c s r = t ^ 2 := by rw [← hT, sq_sqrt hq.le]
  rw [hqt]
  generalize r - c = u at ht2 ⊢
  field_simp
  linear_combination (-1 : ℝ) * ht2

theorem tendsto_three_halves (c : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun r => (r - c) / (s ^ 2 * √(qd c s r))) atTop (𝓝 (1 / s ^ 2)) := by
  -- for `r > c`: `(r − c)/√q = 1/√(1 + s²/(r − c)²)`
  have key : ∀ᶠ r in atTop, (r - c) / (s ^ 2 * √(qd c s r)) =
      1 / s ^ 2 * (1 / √(1 + s ^ 2 * ((r - c)⁻¹) ^ 2)) := by
    filter_upwards [eventually_gt_atTop c] with r hr
    have hu : 0 < r - c := sub_pos.mpr hr
    have : √(qd c s r) = (r - c) * √(1 + s ^ 2 * ((r - c)⁻¹) ^ 2) := by
      have e : qd c s r = (r - c) ^ 2 * (1 + s ^ 2 * ((r - c)⁻¹) ^ 2) := by
        unfold qd; field_simp
      rw [e, sqrt_mul (sq_nonneg _), sqrt_sq hu.le]
    rw [this]
    have : 0 < √(1 + s ^ 2 * ((r - c)⁻¹) ^ 2) := sqrt_pos.mpr (by positivity)
    field_simp
  refine Tendsto.congr' (EventuallyEq.symm key) ?_
  have h0 : Tendsto (fun r : ℝ => r - c) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b + c, fun r hr => by linarith⟩
  have h1 : Tendsto (fun r : ℝ => (r - c)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp h0
  have h2 : Tendsto (fun r : ℝ => 1 + s ^ 2 * ((r - c)⁻¹) ^ 2) atTop (𝓝 1) := by
    have := ((h1.pow 2).const_mul (s ^ 2)).const_add 1
    simpa using this
  have h3 := (continuous_sqrt.tendsto 1).comp h2
  rw [sqrt_one] at h3
  have h4 : Tendsto (fun r => 1 / √(1 + s ^ 2 * ((r - c)⁻¹) ^ 2)) atTop (𝓝 1) := by
    simpa [one_div] using h3.inv₀ one_ne_zero
  have := h4.const_mul (1 / s ^ 2)
  rwa [mul_one] at this

theorem integrableOn_three_halves (c : ℝ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun r => 1 / (qd c s r * √(qd c s r))) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun r _ => hasDerivAt_three_halves c hs r)
    (fun r _ => by
      have hq := qd_pos c hs r
      have : 0 < √(qd c s r) := sqrt_pos.mpr hq
      positivity) (tendsto_three_halves c hs)

/-- `∫₀^∞ dr/((r − c)² + s²)^{3/2} = (1 + c)/s²` when `c² + s² = 1`. -/
theorem integral_three_halves (c : ℝ) {s : ℝ} (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    ∫ r in Ioi (0 : ℝ), 1 / (qd c s r * √(qd c s r)) = (1 + c) / s ^ 2 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hasDerivAt_three_halves c hs r)
    (integrableOn_three_halves c hs) (tendsto_three_halves c hs)]
  have : qd c s 0 = 1 := by unfold qd; nlinarith
  rw [this, sqrt_one]
  field_simp
  ring

/-- CAS22 (B8): `∫₀^∞ dr/((r − cos α)² + sin² α)^{3/2} = 1/(1 − cos α)` for `0 < α < π`. -/
theorem integral_three_halves_angle {α : ℝ} (h0 : 0 < α) (hπ : α < π) :
    ∫ r in Ioi (0 : ℝ), 1 / (qd (cos α) (sin α) r * √(qd (cos α) (sin α) r)) =
      1 / (1 - cos α) := by
  have hs := sin_pos_of_pos_of_lt_pi h0 hπ
  rw [integral_three_halves _ hs (cos_sq_add_sin_sq α)]
  have hc : cos α < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le h0
    simpa using this
  have : sin α ^ 2 = (1 - cos α) * (1 + cos α) := by nlinarith [cos_sq_add_sin_sq α]
  rw [this]
  have : 0 < 1 + cos α := by nlinarith [neg_one_le_cos α, cos_sq_add_sin_sq α, hs]
  field_simp

end QCertBench.DISCADIAB
