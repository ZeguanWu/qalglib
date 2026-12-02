import QCertBench.CHEBTRUNC.Ellipse

/-!
# CHEBTRUNC — the coefficient formula in angle and contour form

ATAP Theorem 3.1's proof (pp. 14–15) converts the coefficient integral between the `x` variable,
the angle `θ` (`x = cos θ`) and the unit circle (`z = e^{iθ}`). Here:

* `integral_div_sqrt`: `∫_{-1}^{1} g(x)/√(1 - x²) dx = ∫_0^π g(cos θ) dθ` for continuous complex `g`
  (Mathlib's `Polynomial.Chebyshev.integral_measureT_eq_integral_cos`, applied to real and imaginary
  parts);
* `chebCoeff_eq_cos`: `a_k = c_k ∫_0^π f(cos θ) cos kθ dθ` with `c_k = 2/π` (`1/π` for `k = 0`);
* `integral_full_period`: `∫_0^{2π} e^{-ikθ} f(cos θ) dθ = 2 ∫_0^π f(cos θ) cos kθ dθ`;
* `circleIntegral_one`: `∮_{|z|=1} z^{-1-k} F(z) dz = i ∫_0^{2π} e^{-ikθ} f(cos θ) dθ` for
  `F(z) = f((z + z⁻¹)/2)`, the contour form of ATAP p. 14.
-/

namespace QCertBench.CHEBTRUNC

open Complex Polynomial Polynomial.Chebyshev MeasureTheory intervalIntegral

open Real (pi_pos)

local notation "π" => Real.pi

/-- The substitution `x = cos θ` for a real integrand (Mathlib). -/
lemma integral_mul_sqrt_inv_real (h : ℝ → ℝ) :
    ∫ x in (-1 : ℝ)..1, h x * √(1 - x ^ 2)⁻¹ = ∫ θ in (0 : ℝ)..π, h (Real.cos θ) := by
  rw [← integral_measureT, integral_measureT_eq_integral_cos]

lemma intervalIntegrable_ofReal {a : ℝ → ℝ} {s t : ℝ}
    (h : IntervalIntegrable a volume s t) :
    IntervalIntegrable (fun x => ((a x : ℝ) : ℂ)) volume s t := by
  rw [intervalIntegrable_iff] at h ⊢
  exact h.ofReal

/-- The substitution `x = cos θ` for a continuous complex integrand. -/
lemma integral_div_sqrt {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Icc (-1) 1)) :
    ∫ x in (-1 : ℝ)..1, g x / ((√(1 - x ^ 2) : ℝ) : ℂ) = ∫ θ in (0 : ℝ)..π, g (Real.cos θ) := by
  have hI : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1) 1 := Set.uIcc_of_le (by norm_num)
  have hre : ContinuousOn (fun x => (g x).re) (Set.uIcc (-1 : ℝ) 1) :=
    hI ▸ continuous_re.comp_continuousOn hg
  have him : ContinuousOn (fun x => (g x).im) (Set.uIcc (-1 : ℝ) 1) :=
    hI ▸ continuous_im.comp_continuousOn hg
  have ia := intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul hre
  have ib := intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul him
  have hcos : Continuous fun θ => g (Real.cos θ) :=
    hg.comp_continuous Real.continuous_cos fun θ => ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have e1 : ∀ x : ℝ, g x / ((√(1 - x ^ 2) : ℝ) : ℂ)
      = (((g x).re * √(1 - x ^ 2)⁻¹ : ℝ) : ℂ) + (((g x).im * √(1 - x ^ 2)⁻¹ : ℝ) : ℂ) * I := by
    intro x
    apply Complex.ext <;> simp [div_eq_mul_inv, Real.sqrt_inv]
  have e2 : ∀ θ : ℝ, g (Real.cos θ)
      = (((g (Real.cos θ)).re : ℝ) : ℂ) + (((g (Real.cos θ)).im : ℝ) : ℂ) * I := by
    intro θ; exact (re_add_im _).symm
  simp_rw [e1]
  rw [intervalIntegral.integral_add (intervalIntegrable_ofReal ia) ((intervalIntegrable_ofReal ib).mul_const I),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_mul_sqrt_inv_real (fun x => (g x).re), integral_mul_sqrt_inv_real (fun x => (g x).im)]
  rw [intervalIntegral.integral_congr (g := fun θ => (((g (Real.cos θ)).re : ℝ) : ℂ)
    + (((g (Real.cos θ)).im : ℝ) : ℂ) * I) fun θ _ => e2 θ]
  have ca : Continuous fun θ => (((g (Real.cos θ)).re : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_re.comp hcos)
  have cb : Continuous fun θ => (((g (Real.cos θ)).im : ℝ) : ℂ) * I :=
    (continuous_ofReal.comp (continuous_im.comp hcos)).mul continuous_const
  rw [intervalIntegral.integral_add (ca.intervalIntegrable _ _) (cb.intervalIntegrable _ _), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]

lemma continuous_chebT (k : ℕ) : Continuous (chebT k) :=
  continuous_ofReal.comp (T ℝ k).continuous

lemma chebT_cos (k : ℕ) (θ : ℝ) : chebT k (Real.cos θ) = ((Real.cos (k * θ) : ℝ) : ℂ) := by
  simp [chebT, T_real_cos]

/-- The coefficient as an angle integral: `a_k = c_k ∫_0^π f(cos θ) cos kθ dθ`. -/
lemma chebCoeff_eq_cos {φ : ℝ → ℂ} (hφ : ContinuousOn φ (Set.Icc (-1) 1)) (k : ℕ) :
    chebCoeff φ k = ((if k = 0 then 1 / π else 2 / π : ℝ) : ℂ) *
      ∫ θ in (0 : ℝ)..π, φ (Real.cos θ) * ((Real.cos (k * θ) : ℝ) : ℂ) := by
  rw [chebCoeff, integral_div_sqrt (g := fun x => φ x * chebT k x) (hφ.mul (continuous_chebT k).continuousOn)]
  simp_rw [chebT_cos]

/-- `θ ↦ f(cos θ)` is continuous when `f` is continuous on `[-1, 1]`. -/
lemma continuous_comp_cos {φ : ℝ → ℂ} (hφ : ContinuousOn φ (Set.Icc (-1) 1)) :
    Continuous fun θ => φ (Real.cos θ) :=
  hφ.comp_continuous Real.continuous_cos fun θ => ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩

/-- Folding the full period: `∫_0^{2π} e^{-ikθ} f(cos θ) dθ = 2 ∫_0^π f(cos θ) cos kθ dθ`. -/
lemma integral_full_period {φ : ℝ → ℂ} (hφ : ContinuousOn φ (Set.Icc (-1) 1)) (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, exp (-((k * θ : ℝ) : ℂ) * I) * φ (Real.cos θ)
      = 2 * ∫ θ in (0 : ℝ)..π, φ (Real.cos θ) * ((Real.cos (k * θ) : ℝ) : ℂ) := by
  set F : ℝ → ℂ := fun θ => exp (-((k * θ : ℝ) : ℂ) * I) * φ (Real.cos θ) with hF
  have hc : Continuous F :=
    (continuous_exp.comp ((continuous_ofReal.comp (continuous_const.mul continuous_id)).neg.mul
      continuous_const)).mul (continuous_comp_cos hφ)
  have hc2 : Continuous fun θ => F (2 * π - θ) := hc.comp (continuous_const.sub continuous_id)
  have hsplit := integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 π)
    (hc.intervalIntegrable (μ := volume) π (2 * π))
  have hsub : ∫ θ in π..2 * π, F θ = ∫ θ in (0 : ℝ)..π, F (2 * π - θ) := by
    rw [integral_comp_sub_left F (2 * π)]; congr 1 <;> ring
  rw [← hsplit, hsub, ← intervalIntegral.integral_add (hc.intervalIntegrable (μ := volume) 0 π)
    (hc2.intervalIntegrable (μ := volume) 0 π), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [hF, Real.cos_two_pi_sub]
  have hper : exp (-(((k : ℝ) * (2 * π - θ) : ℝ) : ℂ) * I) = exp ((((k : ℝ) * θ : ℝ) : ℂ) * I) := by
    have : -((((k : ℝ) * (2 * π - θ) : ℝ) : ℂ) * I)
        = (((k : ℝ) * θ : ℝ) : ℂ) * I + (-k : ℤ) * (2 * π * I) := by push_cast; ring
    rw [neg_mul, this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hcosk : ((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ)
      = (exp ((((k : ℝ) * θ : ℝ) : ℂ) * I) + exp (-((((k : ℝ) * θ : ℝ) : ℂ)) * I)) / 2 := by
    rw [ofReal_cos, ← two_cos]; ring
  rw [hper, hcosk]; ring

/-- The circle `|z| = 1` traced by `circleMap 0 1` is `e^{iθ}`. -/
lemma circleMap_zero_one (θ : ℝ) : circleMap 0 1 θ = exp ((θ : ℂ) * I) := by
  simp [circleMap]

/-- The contour form (ATAP p. 14): for `F(z) = f((z + z⁻¹)/2)`,
`∮_{|z|=1} z^{-1-k} F(z) dz = i ∫_0^{2π} e^{-ikθ} f(cos θ) dθ`. -/
lemma circleIntegral_one (f : ℂ → ℂ) (k : ℕ) :
    (∮ z in C(0, 1), z ^ (-((k : ℤ) + 1)) * f (jouk z))
      = I * ∫ θ in (0 : ℝ)..2 * π, exp (-((k * θ : ℝ) : ℂ) * I) * f (Real.cos θ) := by
  rw [circleIntegral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hpow : exp ((θ : ℂ) * I) ^ (-((k : ℤ) + 1)) = exp (-(((k : ℝ) * θ : ℝ) : ℂ) * I)
      * exp (-((θ : ℂ) * I)) := by
    rw [← exp_int_mul, ← exp_add]; congr 1; push_cast; ring
  have hc : circleMap 0 1 θ = exp ((θ : ℂ) * I) := circleMap_zero_one θ
  rw [deriv_circleMap, jouk_circleMap, smul_eq_mul, hc, hpow]
  have : exp ((θ : ℂ) * I) * exp (-((θ : ℂ) * I)) = 1 := by rw [← exp_add]; simp
  linear_combination (I * exp (-(((k : ℝ) * θ : ℝ) : ℂ) * I) * f (Real.cos θ)) * this

end QCertBench.CHEBTRUNC
