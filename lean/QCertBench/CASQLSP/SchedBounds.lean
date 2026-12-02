import QCertBench.CASQLSP.Schedule

/-!
# CASQLSP: step bounds for the schedule and its angle

With `h ≥ 0`, `t ≥ 0`, `ρ = (a + 1)²/(a + 2)` and `u = 1 + at`:
* `0 ≤ f(t + h) − f(t) ≤ 2ρh/u(t)³` (`sched_step_le`);
* `|f(t + 2h) − 2f(t + h) + f(t)| ≤ 6ρah²/u(t)⁴` (`sched_d2_le`);
* `|φ(t + h) − φ(t)| ≤ 4ρh/u(t)³` (`angle_step_le`);
* `|D²φ| ≤ 2|D²f| + 4(Δf₁)² + 4(Δf₀)²` (`angle_d2_le`);
* the gap: `(cos²φ + sin²φ/κ²)/2 ≥ 1/(4u⁴)` for `t ∈ [0, 1]`, `κ = (a + 1)²` (`angle_gap`).
-/

namespace QCertBench.CASQLSP

open Real

noncomputable section

variable {a : ℝ} (ha : 0 ≤ a)
include ha

lemma uu_mono {t t' : ℝ} (h : t ≤ t') : uu a t ≤ uu a t' := by
  unfold uu; nlinarith

lemma sched_step_nonneg {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) : 0 ≤ sched a (t + h) - sched a t := by
  rw [sched_diff ha t (t + h) ht (by linarith)]
  have := rho_pos ha
  have hu := uu_pos ha ht
  have hu' := uu_pos ha (by linarith : 0 ≤ t + h)
  have : 0 ≤ t + h - t := by linarith
  positivity

lemma sched_step_le {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    sched a (t + h) - sched a t ≤ 2 * rho a * h / uu a t ^ 3 := by
  rw [sched_diff ha t (t + h) ht (by linarith)]
  have hr := rho_pos ha
  have hu := uu_pos ha ht
  have hu' := uu_pos ha (by linarith : 0 ≤ t + h)
  have hle : uu a t ≤ uu a (t + h) := uu_mono ha (by linarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e : t + h - t = h := by ring
  rw [e]
  have h1 : rho a * h * (uu a t + uu a (t + h)) * uu a t ^ 3 ≤ 2 * rho a * h * (uu a t ^ 2 * uu a (t + h) ^ 2) := by
    have key : (uu a t + uu a (t + h)) * uu a t ^ 3 ≤ 2 * (uu a t ^ 2 * uu a (t + h) ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ uu a t ^ 3),
        mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ uu a t ^ 2 * uu a (t + h)),
        mul_pos hu hu', pow_pos hu 2, pow_pos hu' 2]
    nlinarith [mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ rho a * h)]
  linarith

lemma sched_d2_le {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    |sched a (t + 2 * h) - 2 * sched a (t + h) + sched a t| ≤ 6 * rho a * a * h ^ 2 / uu a t ^ 4 := by
  rw [sched_diff2 ha t h ht hh]
  have hr := rho_pos ha
  have h0 := uu_pos ha ht
  have h1 := uu_pos ha (by linarith : 0 ≤ t + h)
  have h2 := uu_pos ha (by linarith : 0 ≤ t + 2 * h)
  have l1 : uu a t ≤ uu a (t + h) := uu_mono ha (by linarith)
  have l2 : uu a t ≤ uu a (t + 2 * h) := uu_mono ha (by linarith)
  have hah : a * h ≤ uu a (t + h) := by unfold uu; nlinarith
  have hnum : 0 ≤ 3 * uu a (t + h) ^ 2 - a ^ 2 * h ^ 2 := by nlinarith [mul_nonneg ha hh]
  rw [abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hd : uu a t ^ 4 ≤ uu a t ^ 2 * uu a (t + 2 * h) ^ 2 := by
    nlinarith [pow_le_pow_left₀ h0.le l2 2, pow_pos h0 2]
  have hnum' : 3 * uu a (t + h) ^ 2 - a ^ 2 * h ^ 2 ≤ 3 * uu a (t + h) ^ 2 := by nlinarith
  have hc : 0 ≤ 2 * rho a * a * h ^ 2 := by positivity
  calc 2 * rho a * a * h ^ 2 * (3 * uu a (t + h) ^ 2 - a ^ 2 * h ^ 2) * uu a t ^ 4
      ≤ 2 * rho a * a * h ^ 2 * (3 * uu a (t + h) ^ 2) * (uu a t ^ 2 * uu a (t + 2 * h) ^ 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hnum' hc) hd (by positivity) (by positivity)
    _ = 6 * rho a * a * h ^ 2 * (uu a t ^ 2 * uu a (t + h) ^ 2 * uu a (t + 2 * h) ^ 2) := by ring

end

/-- `|φ(t') − φ(t)| ≤ 2|f(t') − f(t)|`. -/
lemma angle_diff_le (a t t' : ℝ) : |angle a t' - angle a t| ≤ 2 * |sched a t' - sched a t| := by
  unfold angle
  have := arctan_lip (2 * sched a t - 1) (2 * sched a t' - 1)
  have e : 2 * sched a t' - 1 - (2 * sched a t - 1) = 2 * (sched a t' - sched a t) := by ring
  rw [e, abs_mul, abs_two] at this
  have e2 : π / 4 + arctan (2 * sched a t' - 1) - (π / 4 + arctan (2 * sched a t - 1)) =
      arctan (2 * sched a t' - 1) - arctan (2 * sched a t - 1) := by ring
  rw [e2]; exact this

/-- `|D²φ| ≤ 2|D²f| + 4(Δf₁)² + 4(Δf₀)²`. -/
lemma angle_d2_le (a t₀ t₁ t₂ : ℝ) :
    |angle a t₂ - 2 * angle a t₁ + angle a t₀| ≤
      2 * |sched a t₂ - 2 * sched a t₁ + sched a t₀| + 4 * (sched a t₂ - sched a t₁) ^ 2 +
        4 * (sched a t₁ - sched a t₀) ^ 2 := by
  unfold angle
  have := arctan_d2 (2 * sched a t₀ - 1) (2 * sched a t₁ - 1) (2 * sched a t₂ - 1)
  have e : π / 4 + arctan (2 * sched a t₂ - 1) - 2 * (π / 4 + arctan (2 * sched a t₁ - 1)) +
      (π / 4 + arctan (2 * sched a t₀ - 1)) =
      arctan (2 * sched a t₂ - 1) - 2 * arctan (2 * sched a t₁ - 1) + arctan (2 * sched a t₀ - 1) := by
    ring
  rw [e]
  have e1 : 2 * sched a t₂ - 1 - 2 * (2 * sched a t₁ - 1) + (2 * sched a t₀ - 1) =
      2 * (sched a t₂ - 2 * sched a t₁ + sched a t₀) := by ring
  have e2 : 2 * sched a t₂ - 1 - (2 * sched a t₁ - 1) = 2 * (sched a t₂ - sched a t₁) := by ring
  have e3 : 2 * sched a t₀ - 1 - (2 * sched a t₁ - 1) = -(2 * (sched a t₁ - sched a t₀)) := by ring
  rw [e1, e2, e3, abs_mul, abs_two, neg_sq, mul_pow, mul_pow] at this
  linarith

/-- The rotation: `cos²φ = (1 − f)²/r²`, `sin²φ = f²/r²`. -/
lemma cos_sq_angle (a t : ℝ) :
    Real.cos (angle a t) ^ 2 = (1 - sched a t) ^ 2 / ((1 - sched a t) ^ 2 + sched a t ^ 2) ∧
    Real.sin (angle a t) ^ 2 = sched a t ^ 2 / ((1 - sched a t) ^ 2 + sched a t ^ 2) := by
  unfold angle
  set f := sched a t
  have hx : 0 < 1 + (2 * f - 1) ^ 2 := by positivity
  have hsq : Real.sqrt (1 + (2 * f - 1) ^ 2) ^ 2 = 1 + (2 * f - 1) ^ 2 := Real.sq_sqrt hx.le
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : (1 - f) ^ 2 + f ^ 2 ≠ 0 := by nlinarith [sq_nonneg (2 * f - 1)]
  rw [Real.cos_add, Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_arctan,
    Real.sin_arctan]
  constructor
  · have e : (√2 / 2 * (1 / √(1 + (2 * f - 1) ^ 2)) - √2 / 2 * ((2 * f - 1) / √(1 + (2 * f - 1) ^ 2))) ^ 2
        = √2 ^ 2 / 4 * (1 - (2 * f - 1)) ^ 2 / √(1 + (2 * f - 1) ^ 2) ^ 2 := by ring
    rw [e, hsq, hs2]
    field_simp
    ring
  · have e : (√2 / 2 * (1 / √(1 + (2 * f - 1) ^ 2)) + √2 / 2 * ((2 * f - 1) / √(1 + (2 * f - 1) ^ 2))) ^ 2
        = √2 ^ 2 / 4 * (1 + (2 * f - 1)) ^ 2 / √(1 + (2 * f - 1) ^ 2) ^ 2 := by ring
    rw [e, hsq, hs2]
    field_simp
    ring

/-- **The gap of `H(s)` along the schedule**: `(cos²φ + sin²φ/κ²)/2 ≥ 1/(4u⁴)`, `κ = (a + 1)²`. -/
lemma angle_gap {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / (4 * uu a t ^ 4) ≤
      (Real.cos (angle a t) ^ 2 + Real.sin (angle a t) ^ 2 / ((a + 1) ^ 2) ^ 2) / 2 := by
  obtain ⟨hc, hs⟩ := cos_sq_angle a t
  rw [hc, hs]
  set f := sched a t
  have hf0 : 0 ≤ f := sched_nonneg ha ht
  have hf1 : f ≤ 1 := sched_le_one ha ht ht1
  have hg := gap_identity ha t ht
  have hu := uu_pos ha ht
  have hκ : 1 ≤ (a + 1) ^ 2 := by nlinarith
  set κ := (a + 1) ^ 2
  have hr0 : 0 < (1 - f) ^ 2 + f ^ 2 := by nlinarith
  have hr1 : (1 - f) ^ 2 + f ^ 2 ≤ 1 := by nlinarith
  -- `1 − f + f/κ = 1/u²`
  have hg' : 1 - f + f / κ = 1 / uu a t ^ 2 := by rw [← hg]; field_simp; ring
  have hq : (1 - f + f / κ) ^ 2 / 2 ≤ (1 - f) ^ 2 + (f / κ) ^ 2 := by
    nlinarith [sq_nonneg (1 - f - f / κ)]
  set r := (1 - f) ^ 2 + f ^ 2 with hr
  have hr' : 1 ≤ 1 / r := by rw [le_div_iff₀ hr0]; linarith
  have hmain : (1 - f) ^ 2 + (f / κ) ^ 2 ≤ (1 - f) ^ 2 / r + f ^ 2 / r / κ ^ 2 := by
    have e1 : (1 - f) ^ 2 / r = (1 - f) ^ 2 * (1 / r) := by ring
    have e2 : f ^ 2 / r / κ ^ 2 = (f / κ) ^ 2 * (1 / r) := by ring
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left hr' (sq_nonneg (1 - f)),
      mul_le_mul_of_nonneg_left hr' (sq_nonneg (f / κ))]
  have h4 : 1 / (4 * uu a t ^ 4) = (1 / uu a t ^ 2) ^ 2 / 4 := by
    rw [div_pow, one_pow, ← pow_mul]; ring
  rw [h4, ← hg']
  linarith

end QCertBench.CASQLSP
