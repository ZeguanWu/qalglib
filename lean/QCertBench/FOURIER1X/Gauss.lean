import QCertBench.FOURIER1X.Statement

/-!
# FOURIER1X: Gaussian integrals, the representation (19)–(20), and the tail bound (28)

* `integral_gauss`: `∫ e^{−z²/2} dz = √(2π)`; `integral_gauss_phase`: `∫ e^{−z²/2} e^{−iωz} dz = √(2π) e^{−ω²/2}`
  (the Gaussian integral with a complex shift that `CKS` uses throughout §3, via Mathlib's `integral_cexp_quadratic`).
* `integral_moment`: `∫ z e^{−z²/2} e^{−iyz} dz = −iy ∫ e^{−z²/2} e^{−iyz} dz`, since
  `d/dz e^{−z²/2−iyz} = (−z − iy) e^{−z²/2−iyz}` integrates to `0`.
* `integralRep`: (19) and (20).
* `gauss_tail`: (28), `∫_a^∞ e^{−z²/2} dz ≤ (√(2π)/2) e^{−a²/2}` for `a ≥ 0`, cited by `CKS` from AS64 7.1.13 and proved
  here for the needed case (rule 4): `z = s + a` and `(s + a)² ≥ s² + a²`.
-/

namespace QCertBench.FOURIER1X

open MeasureTheory

noncomputable section

lemma sqrt_two_pi_pos : 0 < Real.sqrt (2 * Real.pi) :=
  Real.sqrt_pos.2 (by positivity)

lemma sqrt_two_pi_ne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast sqrt_two_pi_pos.ne'

/-- `e^{−z²/2}` is integrable. -/
lemma integrable_gauss : Integrable (fun z : ℝ => Real.exp (-z ^ 2 / 2)) := by
  refine (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).congr
    (Filter.Eventually.of_forall fun z => ?_)
  simp only
  congr 1
  ring

/-- `∫ e^{−z²/2} dz = √(2π)`. -/
lemma integral_gauss : ∫ z : ℝ, Real.exp (-z ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
  have h := integral_gaussian (1 / 2)
  have e : (fun z : ℝ => Real.exp (-(1 / 2) * z ^ 2)) = fun z => Real.exp (-z ^ 2 / 2) := by
    funext z
    congr 1
    ring
  rw [e] at h
  rw [h]
  congr 1
  ring

/-- `e^{−z²/2 − iyz}` in the shape of Mathlib's complex Gaussian lemmas. -/
def qF (y z : ℝ) : ℂ :=
  Complex.exp (-(1 / 2 : ℂ) * (z : ℂ) ^ 2 + (-Complex.I * y) * z + 0)

lemma qF_eq (y z : ℝ) :
    (Real.exp (-z ^ 2 / 2) : ℂ) * Complex.exp (-Complex.I * ((y * z : ℝ) : ℂ)) = qF y z := by
  rw [qF, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_qF (y z : ℝ) : ‖qF y z‖ = Real.exp (-z ^ 2 / 2) := by
  rw [← qF_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    show -Complex.I * ((y * z : ℝ) : ℂ) = ((-(y * z) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma continuous_qF (y : ℝ) : Continuous (qF y) := by
  unfold qF
  fun_prop

lemma integrable_qF (y : ℝ) : Integrable (qF y) :=
  integrable_cexp_quadratic (b := 1 / 2) (by norm_num) (-Complex.I * y) 0

lemma integrable_mul_qF (y : ℝ) : Integrable (fun z : ℝ => (z : ℂ) * qF y z) := by
  have hg := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).norm
  refine hg.mono' (Complex.continuous_ofReal.mul (continuous_qF y)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_mul, norm_qF, Complex.norm_real, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply le_of_eq
  congr 2
  ring

/-- `∫ e^{−z²/2 − iωz} dz = √(2π) e^{−ω²/2}`. -/
lemma integral_qF (ω : ℝ) : ∫ z : ℝ, qF ω z = (Real.sqrt (2 * Real.pi) : ℂ) * (Real.exp (-ω ^ 2 / 2) : ℂ) := by
  unfold qF
  rw [integral_cexp_quadratic (b := -(1 / 2 : ℂ)) (by norm_num)]
  have h1 : ((Real.pi : ℂ) / -(-(1 / 2) : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) := by
    rw [show ((Real.pi : ℂ) / -(-(1 / 2) : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    norm_num
  have h2 : (0 : ℂ) - (-Complex.I * ω) ^ 2 / (4 * -(1 / 2)) = ((-ω ^ 2 / 2 : ℝ) : ℂ) := by
    have hI : (-Complex.I * ω) ^ 2 = -(ω : ℂ) ^ 2 := by
      rw [mul_pow, neg_sq, Complex.I_sq]
      ring
    rw [hI]
    push_cast
    ring
  rw [h1, h2, ← Complex.ofReal_exp]

/-- `∫ e^{−z²/2} e^{−iωz} dz = √(2π) e^{−ω²/2}`. -/
lemma integral_gauss_phase (ω : ℝ) :
    ∫ z : ℝ, (Real.exp (-z ^ 2 / 2) : ℂ) * Complex.exp (-Complex.I * ((ω * z : ℝ) : ℂ)) =
      (Real.sqrt (2 * Real.pi) : ℂ) * (Real.exp (-ω ^ 2 / 2) : ℂ) := by
  simp_rw [qF_eq]
  exact integral_qF ω

lemma hasDerivAt_qF (y z : ℝ) : HasDerivAt (qF y) ((-(z : ℂ) - Complex.I * y) * qF y z) z := by
  have h : HasDerivAt (fun w : ℂ => -(1 / 2 : ℂ) * w ^ 2 + (-Complex.I * y) * w + 0)
      (-(1 / 2 : ℂ) * (2 * (z : ℂ)) + (-Complex.I * y)) (z : ℂ) := by
    have h1 := ((hasDerivAt_pow 2 (z : ℂ)).const_mul (-(1 / 2 : ℂ))).add
      ((hasDerivAt_id (z : ℂ)).const_mul (-Complex.I * y))
    have h2 := h1.add_const 0
    convert h2 using 1 <;> norm_num
  have h3 := h.cexp.comp_ofReal
  unfold qF
  convert h3 using 1
  ring

/-- `∫ z e^{−z²/2 − iyz} dz = −iy √(2π) e^{−y²/2}`. -/
lemma integral_moment (y : ℝ) :
    ∫ z : ℝ, (z : ℂ) * qF y z = -Complex.I * y * ((Real.sqrt (2 * Real.pi) : ℂ) * (Real.exp (-y ^ 2 / 2) : ℂ)) := by
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable (fun z => hasDerivAt_qF y z)
    (((integrable_mul_qF y).neg).sub ((integrable_qF y).const_mul (Complex.I * y)) |>.congr
      (Filter.Eventually.of_forall fun z => by simp only [Pi.sub_apply, Pi.neg_apply]; ring))
    (integrable_qF y)
  have e : ∫ z : ℝ, (-(z : ℂ) - Complex.I * y) * qF y z =
      -(∫ z : ℝ, (z : ℂ) * qF y z) - Complex.I * y * ∫ z : ℝ, qF y z := by
    have h1 : (fun z : ℝ => (-(z : ℂ) - Complex.I * y) * qF y z) =
        fun z : ℝ => -((z : ℂ) * qF y z) - Complex.I * y * qF y z := by
      funext z
      ring
    have i1 : Integrable (fun z : ℝ => -((z : ℂ) * qF y z)) := (integrable_mul_qF y).neg
    have i2 : Integrable (fun z : ℝ => Complex.I * y * qF y z) := (integrable_qF y).const_mul _
    rw [h1, integral_sub i1 i2, integral_neg, integral_const_mul]
  rw [e, integral_qF] at h0
  linear_combination -h0

/-- **`CKS` (19)–(20).** -/
theorem integralRep : IntegralRep := by
  have key : ∀ y : ℝ, Complex.I / (Real.sqrt (2 * Real.pi) : ℂ) *
      ∫ z : ℝ, (z : ℂ) * (Real.exp (-z ^ 2 / 2) : ℂ) * Complex.exp (-Complex.I * ((y * z : ℝ) : ℂ)) =
        ((y * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ) := by
    intro y
    have e : (fun z : ℝ => (z : ℂ) * (Real.exp (-z ^ 2 / 2) : ℂ) *
        Complex.exp (-Complex.I * ((y * z : ℝ) : ℂ))) = fun z : ℝ => (z : ℂ) * qF y z := by
      funext z
      rw [mul_assoc, qF_eq]
    rw [e, integral_moment]
    calc Complex.I / (Real.sqrt (2 * Real.pi) : ℂ) *
          (-Complex.I * y * ((Real.sqrt (2 * Real.pi) : ℂ) * (Real.exp (-y ^ 2 / 2) : ℂ)))
        = -(Complex.I * Complex.I) * ((y : ℂ) * (Real.exp (-y ^ 2 / 2) : ℂ)) *
            ((Real.sqrt (2 * Real.pi) : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ)) := by ring
      _ = ((y * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ) := by
        rw [Complex.I_mul_I, div_self sqrt_two_pi_ne]
        push_cast
        ring
  refine ⟨fun y => (key y).symm, fun x hx => ?_⟩
  rw [← integral_const_mul]
  simp_rw [key]
  -- `∫_0^∞ xy e^{−(xy)²/2} dy = 1/x`
  have hb : 0 < ((x ^ 2 / 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  have h := integral_mul_cexp_neg_mul_sq hb
  have e2 : (fun y : ℝ => (((x * y) * Real.exp (-(x * y) ^ 2 / 2) : ℝ) : ℂ)) =
      fun y : ℝ => (x : ℂ) * ((y : ℂ) * Complex.exp (-((x ^ 2 / 2 : ℝ) : ℂ) * (y : ℂ) ^ 2)) := by
    funext y
    push_cast
    ring_nf
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [e2, integral_const_mul, h]
  push_cast
  field_simp

/-! ## The tail bound (28) -/

lemma integral_Ioi_shift (f : ℝ → ℝ) (a : ℝ) :
    ∫ z in Set.Ioi a, f z = ∫ s in Set.Ioi 0, f (s + a) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) ((Set.Ioi a).indicator f) a]
  congr 1
  funext s
  simp only [Set.indicator_apply, Set.mem_Ioi, lt_add_iff_pos_left]

/-- **`CKS` (28)**, cited from `AS64` 7.1.13 and proved for `a ≥ 0` (rule 4):
`∫_a^∞ e^{−z²/2} dz ≤ (√(2π)/2) e^{−a²/2}`. -/
lemma gauss_tail {a : ℝ} (ha : 0 ≤ a) :
    ∫ z in Set.Ioi a, Real.exp (-z ^ 2 / 2) ≤ Real.sqrt (2 * Real.pi) / 2 * Real.exp (-a ^ 2 / 2) := by
  rw [integral_Ioi_shift (fun z => Real.exp (-z ^ 2 / 2)) a]
  have hi1 : IntegrableOn (fun s : ℝ => Real.exp (-(s + a) ^ 2 / 2)) (Set.Ioi 0) :=
    (integrable_gauss.comp_add_right a).integrableOn
  have hi2 : IntegrableOn (fun s : ℝ => Real.exp (-a ^ 2 / 2) * Real.exp (-s ^ 2 / 2)) (Set.Ioi 0) :=
    (integrable_gauss.const_mul _).integrableOn
  calc ∫ s in Set.Ioi 0, Real.exp (-(s + a) ^ 2 / 2)
      ≤ ∫ s in Set.Ioi 0, Real.exp (-a ^ 2 / 2) * Real.exp (-s ^ 2 / 2) := by
        refine setIntegral_mono_on hi1 hi2 measurableSet_Ioi fun s hs => ?_
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have : 0 ≤ s * a := mul_nonneg (le_of_lt hs) ha
        nlinarith
    _ = Real.exp (-a ^ 2 / 2) * (Real.sqrt (2 * Real.pi) / 2) := by
        rw [integral_const_mul]
        congr 1
        have h := integral_gaussian_Ioi (1 / 2)
        have e : (fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2)) = fun x => Real.exp (-x ^ 2 / 2) := by
          funext x
          congr 1
          ring
        rw [e] at h
        rw [h]
        congr 2
        ring
    _ = Real.sqrt (2 * Real.pi) / 2 * Real.exp (-a ^ 2 / 2) := by ring
