import QCertBench.APPROXERF.Model

/-!
# APPROXSIGN: facts about the error function

`erf` is `APPROXERF.erf`, `(2/√π) ∫₀ˣ e^{−t²} dt`. This file proves what `LC17a` Lemma 10 and its proof use:
`erf` is odd and nondecreasing, `|erf| ≤ 1`, and the bound `erfc(y) = 1 − erf(y) ≤ e^{−y²}/(y√π)` for
`y > 0` (`LC17a` p. 25, proof of Lemma 10: `erfc(x) ≤ (2/√π) ∫_x^∞ (y/x) e^{−y²} dy = e^{−x²}/(x√π)`).
The value `∫₀^∞ e^{−t²} dt = √π/2` is Mathlib's `integral_gaussian_Ioi`.
-/

namespace QCertBench.APPROXSIGN

open QCertBench.APPROXERF MeasureTheory Filter Topology

noncomputable section

/-- The Gaussian integrand `e^{−t²}`. -/
abbrev gauss (t : ℝ) : ℝ := Real.exp (-t ^ 2)

theorem continuous_gauss : Continuous gauss := by
  unfold gauss; fun_prop

theorem gauss_intervalIntegrable (a b : ℝ) : IntervalIntegrable gauss volume a b :=
  continuous_gauss.intervalIntegrable a b

theorem erf_eq (x : ℝ) : erf x = 2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..x, gauss t := rfl

theorem sqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos

/-- `∫₀^{−x} e^{−t²} = −∫₀^x e^{−t²}`. -/
theorem integral_gauss_neg (x : ℝ) :
    ∫ t in (0 : ℝ)..(-x), gauss t = -∫ t in (0 : ℝ)..x, gauss t := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) gauss
  simp only [gauss, neg_sq, neg_zero] at h
  simp only [gauss]
  rw [h, intervalIntegral.integral_symm]

/-- `erf` is odd. -/
theorem erf_odd (x : ℝ) : erf (-x) = -erf x := by
  rw [erf_eq, erf_eq, integral_gauss_neg]; ring

/-- `∫₀^b e^{−t²} − ∫₀^a e^{−t²} = ∫_a^b e^{−t²}`. -/
theorem integral_gauss_sub (a b : ℝ) :
    (∫ t in (0 : ℝ)..b, gauss t) - ∫ t in (0 : ℝ)..a, gauss t = ∫ t in a..b, gauss t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (gauss_intervalIntegrable 0 a)
    (gauss_intervalIntegrable a b)]
  ring

/-- `erf` is nondecreasing. -/
theorem erf_mono {a b : ℝ} (hab : a ≤ b) : erf a ≤ erf b := by
  rw [erf_eq, erf_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := integral_gauss_sub a b
  have h0 : 0 ≤ ∫ t in a..b, gauss t :=
    intervalIntegral.integral_nonneg hab fun t _ => (Real.exp_pos _).le
  linarith

/-- `∫₀^R e^{−t²} → √π/2` as `R → ∞`. -/
theorem tendsto_integral_gauss :
    Tendsto (fun R => ∫ t in (0 : ℝ)..R, gauss t) atTop (𝓝 (Real.sqrt Real.pi / 2)) := by
  have hf : (fun x : ℝ => Real.exp (-1 * x ^ 2)) = gauss := by
    funext x; simp [gauss]
  have hint : IntegrableOn gauss (Set.Ioi 0) volume := by
    rw [← hf]; exact (integrable_exp_neg_mul_sq one_pos).integrableOn
  have h := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hval : ∫ x in Set.Ioi (0 : ℝ), gauss x = Real.sqrt Real.pi / 2 := by
    rw [← hf, integral_gaussian_Ioi, div_one]
  rwa [hval] at h

/-- `∫₀^y e^{−t²} ≤ √π/2`. -/
theorem integral_gauss_le (y : ℝ) : ∫ t in (0 : ℝ)..y, gauss t ≤ Real.sqrt Real.pi / 2 := by
  apply ge_of_tendsto tendsto_integral_gauss
  filter_upwards [eventually_ge_atTop y] with R hR
  have h := integral_gauss_sub y R
  have h0 : 0 ≤ ∫ t in y..R, gauss t :=
    intervalIntegral.integral_nonneg hR fun t _ => (Real.exp_pos _).le
  linarith

theorem erf_le_one (y : ℝ) : erf y ≤ 1 := by
  rw [erf_eq]
  have h := integral_gauss_le y
  have hs := sqrt_pi_pos
  calc 2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..y, gauss t
      ≤ 2 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 := by field_simp

theorem neg_one_le_erf (y : ℝ) : -1 ≤ erf y := by
  have := erf_le_one (-y)
  rw [erf_odd] at this
  linarith

/-- `|erf| ≤ 1`. -/
theorem abs_erf_le_one (y : ℝ) : |erf y| ≤ 1 :=
  abs_le.2 ⟨neg_one_le_erf y, erf_le_one y⟩

/-- The antiderivative of `(t/y₀) e^{−t²}`. -/
theorem hasDerivAt_tail (y₀ t : ℝ) :
    HasDerivAt (fun s => -Real.exp (-s ^ 2) / (2 * y₀)) (t / y₀ * gauss t) t := by
  have h1 : HasDerivAt (fun s : ℝ => -s ^ 2) (-(2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).fun_neg
  have h2 : HasDerivAt (fun s => Real.exp (-s ^ 2)) (Real.exp (-t ^ 2) * -(2 * t)) t :=
    (Real.hasDerivAt_exp _).comp t h1
  have h3 := h2.fun_neg.div_const (2 * y₀)
  convert h3 using 1
  try simp only [gauss]
  by_cases hy : y₀ = 0
  · simp [hy]
  · field_simp

/-- `∫_{y₀}^R e^{−t²} ≤ e^{−y₀²}/(2y₀)` for `0 < y₀ ≤ R`. -/
theorem integral_gauss_tail_le {y₀ R : ℝ} (hy : 0 < y₀) (hR : y₀ ≤ R) :
    ∫ t in y₀..R, gauss t ≤ Real.exp (-y₀ ^ 2) / (2 * y₀) := by
  have hcont : Continuous fun t => t / y₀ * gauss t := by
    have := continuous_gauss; fun_prop
  have hmono : ∫ t in y₀..R, gauss t ≤ ∫ t in y₀..R, t / y₀ * gauss t := by
    apply intervalIntegral.integral_mono_on hR (gauss_intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)
    intro t ht
    have h1 : 1 ≤ t / y₀ := by rw [le_div_iff₀ hy]; linarith [ht.1]
    have h2 : 0 < gauss t := Real.exp_pos _
    nlinarith
  have hftc : ∫ t in y₀..R, t / y₀ * gauss t =
      -Real.exp (-R ^ 2) / (2 * y₀) - -Real.exp (-y₀ ^ 2) / (2 * y₀) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_tail y₀ t)
      (hcont.intervalIntegrable _ _)
  have hpos : 0 ≤ Real.exp (-R ^ 2) / (2 * y₀) := by positivity
  rw [hftc] at hmono
  have : -Real.exp (-R ^ 2) / (2 * y₀) - -Real.exp (-y₀ ^ 2) / (2 * y₀) =
      Real.exp (-y₀ ^ 2) / (2 * y₀) - Real.exp (-R ^ 2) / (2 * y₀) := by ring
  linarith

/-- **`erfc(y) ≤ e^{−y²}/(y√π)`** for `y > 0` (`LC17a`, proof of Lemma 10). -/
theorem one_sub_erf_le {y : ℝ} (hy : 0 < y) :
    1 - erf y ≤ Real.exp (-y ^ 2) / (y * Real.sqrt Real.pi) := by
  have htail : Real.sqrt Real.pi / 2 - ∫ t in (0 : ℝ)..y, gauss t ≤ Real.exp (-y ^ 2) / (2 * y) := by
    have h := tendsto_integral_gauss.sub_const (∫ t in (0 : ℝ)..y, gauss t)
    apply le_of_tendsto h
    filter_upwards [eventually_ge_atTop y] with R hR
    rw [integral_gauss_sub]
    exact integral_gauss_tail_le hy hR
  have hs := sqrt_pi_pos
  have h1 : 1 - erf y = 2 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2 - ∫ t in (0 : ℝ)..y, gauss t) := by
    rw [erf_eq]; field_simp
  rw [h1]
  calc 2 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2 - ∫ t in (0 : ℝ)..y, gauss t)
      ≤ 2 / Real.sqrt Real.pi * (Real.exp (-y ^ 2) / (2 * y)) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = Real.exp (-y ^ 2) / (y * Real.sqrt Real.pi) := by field_simp

end

end QCertBench.APPROXSIGN
