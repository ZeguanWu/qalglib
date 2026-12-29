import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# MATCONC: the scalar integral behind the relative entropy

`Rus07`: M. B. Ruskai, *Another short and elementary proof of strong subadditivity of quantum
entropy*, arXiv:quant-ph/0604206v1, §2.3, Eqs. (8)–(9), p. 4: for `w > 0`,
`−log w = (1 − w) + ∫₀^∞ (w − 1)²/(w + t) · 1/(1 + t)² dt`.

Ruskai calls (8) "easily verified". Here (9) is verified by the antiderivative
`log(w + t) − log(1 + t) − (w − 1)/(1 + t)`, which tends to `0` at infinity. `integral_kern` is (9) at
`w = y/x`, multiplied by `x`: for `x = e^a` and `y = e^b`,
`x(a − b) − x + y = ∫₀^∞ (y − x)²/(y + tx) · 1/(1 + t)² dt`.
-/

namespace QAlgLib.MATCONC

open MeasureTheory Set Filter Topology

noncomputable section

/-- The integrand of `Rus07` (9): `(w − 1)²/(w + t) · 1/(1 + t)²`. -/
def ruskaiF (w t : ℝ) : ℝ := (w - 1) ^ 2 / (w + t) * (1 / (1 + t) ^ 2)

/-- An antiderivative of `ruskaiF w`. -/
def ruskaiP (w t : ℝ) : ℝ := Real.log (w + t) - Real.log (1 + t) - (w - 1) / (1 + t)

lemma hasDerivAt_ruskaiP {w t : ℝ} (hw : 0 < w) (ht : 0 ≤ t) :
    HasDerivAt (ruskaiP w) (ruskaiF w t) t := by
  have h1 : w + t ≠ 0 := by positivity
  have h2 : 1 + t ≠ 0 := by positivity
  have d1 : HasDerivAt (fun t : ℝ => w + t) 1 t := (hasDerivAt_id t).const_add w
  have d2 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := (hasDerivAt_id t).const_add 1
  have h := ((d1.log h1).sub (d2.log h2)).sub ((hasDerivAt_const t (w - 1)).div d2 h2)
  have e : 1 / (w + t) - 1 / (1 + t) - (0 * (1 + t) - (w - 1) * 1) / (1 + t) ^ 2 = ruskaiF w t := by
    rw [ruskaiF]
    field_simp
    ring
  rw [← e]
  exact h

lemma tendsto_ruskaiP {w : ℝ} (hw : 0 < w) : Tendsto (ruskaiP w) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => (w - 1) / (1 + t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  have h2 : Tendsto (fun t : ℝ => Real.log (1 + (w - 1) / (1 + t))) atTop (𝓝 0) := by
    have h := (h1.const_add 1).log (by norm_num)
    simpa using h
  have h3 : (fun t : ℝ => Real.log (1 + (w - 1) / (1 + t)) - (w - 1) / (1 + t)) =ᶠ[atTop]
      ruskaiP w := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h4 : 1 + (w - 1) / (1 + t) = (w + t) / (1 + t) := by
      field_simp
      ring
    rw [ruskaiP, h4, Real.log_div (by positivity) (by positivity)]
  simpa using (h2.sub h1).congr' h3

lemma ruskaiF_nonneg {w t : ℝ} (hw : 0 < w) (ht : 0 ≤ t) : 0 ≤ ruskaiF w t := by
  unfold ruskaiF
  positivity

lemma integrableOn_ruskaiF {w : ℝ} (hw : 0 < w) : IntegrableOn (ruskaiF w) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun _ ht => hasDerivAt_ruskaiP hw ht)
    (fun _ ht => ruskaiF_nonneg hw (le_of_lt ht)) (tendsto_ruskaiP hw)

/-- **`Rus07` (9)**: `−log w = (1 − w) + ∫₀^∞ (w − 1)²/(w + t) · 1/(1 + t)² dt` for `w > 0`. -/
lemma neg_log_eq {w : ℝ} (hw : 0 < w) :
    -Real.log w = (1 - w) + ∫ t in Ioi (0 : ℝ), ruskaiF w t := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun _ ht => hasDerivAt_ruskaiP hw ht)
    (fun _ ht => ruskaiF_nonneg hw (le_of_lt ht)) (tendsto_ruskaiP hw)]
  simp only [ruskaiP, add_zero, Real.log_one, div_one]
  ring

/-- The integrand of `Rus07` (7) for numbers: `(y − x)²/(y + tx) · 1/(1 + t)²`. -/
def kern (x y t : ℝ) : ℝ := (y - x) ^ 2 / (y + t * x) * (1 / (1 + t) ^ 2)

lemma kern_eq {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    kern x y t = x * ruskaiF (y / x) t := by
  have h1 : y + t * x ≠ 0 := by positivity
  have h2 : y / x + t ≠ 0 := by positivity
  have h3 : y + x * t ≠ 0 := by positivity
  unfold kern ruskaiF
  field_simp

lemma integrableOn_kern {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : IntegrableOn (kern x y) (Ioi 0) := by
  have h : IntegrableOn (fun t => x * ruskaiF (y / x) t) (Ioi 0) :=
    (integrableOn_ruskaiF (div_pos hy hx)).const_mul x
  exact h.congr_fun (fun _ ht => (kern_eq hx hy ht).symm) measurableSet_Ioi

/-- `x(a − b) − x + y = ∫₀^∞ (y − x)²/(y + tx) · 1/(1 + t)² dt` for `x = e^a`, `y = e^b`. -/
lemma integral_kern (a b : ℝ) :
    ∫ t in Ioi (0 : ℝ), kern (Real.exp a) (Real.exp b) t =
      Real.exp a * (a - b) - Real.exp a + Real.exp b := by
  have hx := Real.exp_pos a
  have hy := Real.exp_pos b
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ ht => kern_eq hx hy ht, integral_const_mul]
  have h := neg_log_eq (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne', Real.log_exp, Real.log_exp] at h
  have h1 : ∫ t in Ioi (0 : ℝ), ruskaiF (Real.exp b / Real.exp a) t =
      a - b - 1 + Real.exp b / Real.exp a := by linarith
  rw [h1]
  field_simp

end

end QAlgLib.MATCONC
