import QCertBench.FOURIER1X.Lemma13

/-!
# FOURIER1X: Lemma 12 (truncating the integral)

* `inner_y`: `∫_0^{y_J} z e^{−z²/2} e^{−ixyz} dy = e^{−z²/2}(1 − e^{−ixy_Jz})/(ix)` (the identity used for (22)).
* `gFun_eq`: (22), by Fubini on the rectangle.
* `gFun_sub_le`: (23)–(27), `|g(x) − 1/x| ≤ (1/|x|)(e^{−(xy_J)²/2} + 2e^{−z_K²/2})`, with (28) (`gauss_tail`).
* `logs`: the arithmetic of `L = log(κ/ε)` and `M = log(16κ/ε)` on the range of R3 (`L ≤ M ≤ 5L`, `M ≥ 1`,
  `e^{−M} = ε/(16κ)`), shared with Lemma 11.
* `lemma12`, with `y_J = κ√(2M)`, `z_K = √(2M)` and `C = 4`.
-/

namespace QCertBench.FOURIER1X

open MeasureTheory QCertBench.APPROXINV

noncomputable section

/-- `∫_0^{y_J} z e^{−z²/2} e^{−ixyz} dy = (1/(ix)) e^{−z²/2}(1 − e^{−ixy_Jz})`. -/
lemma inner_y {x : ℝ} (hx : x ≠ 0) (yJ z : ℝ) :
    ∫ y in (0 : ℝ)..yJ, (z : ℂ) * (Real.exp (-z ^ 2 / 2) : ℂ) * Complex.exp (-Complex.I * ((x * y * z : ℝ) : ℂ)) =
      1 / (Complex.I * x) * ((Real.exp (-z ^ 2 / 2) : ℂ) *
        (1 - Complex.exp (-Complex.I * ((x * yJ * z : ℝ) : ℂ)))) := by
  by_cases hz : z = 0
  · subst hz
    simp
  · have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz
    have hc : (-Complex.I * x * z : ℂ) ≠ 0 := by
      simp [hx', hz', Complex.I_ne_zero]
    have e : (fun y : ℝ => (z : ℂ) * (Real.exp (-z ^ 2 / 2) : ℂ) *
        Complex.exp (-Complex.I * ((x * y * z : ℝ) : ℂ))) =
        fun y : ℝ => ((z : ℂ) * (Real.exp (-z ^ 2 / 2) : ℂ)) *
          Complex.exp ((-Complex.I * x * z) * (y : ℂ)) := by
      funext y
      congr 2
      push_cast
      ring
    rw [e, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
    have e2 : Complex.exp (-Complex.I * ((x * yJ * z : ℝ) : ℂ)) =
        Complex.exp ((-Complex.I * x * z) * (yJ : ℂ)) := by
      congr 1
      push_cast
      ring
    rw [e2]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp
    ring

/-- **`CKS` (22)**: for `x ≠ 0` and `z_K ≥ 0`, `g(x) = (1/(√(2π)x)) ∫_{−z_K}^{z_K} e^{−z²/2}(1 − e^{−ixy_Jz}) dz`. -/
lemma gFun_eq {x : ℝ} (hx : x ≠ 0) (yJ : ℝ) {zK : ℝ} (hz : 0 ≤ zK) :
    gFun yJ zK x = 1 / ((Real.sqrt (2 * Real.pi) : ℂ) * x) *
      ∫ z in (-zK)..zK, (Real.exp (-z ^ 2 / 2) : ℂ) * (1 - Complex.exp (-Complex.I * ((x * yJ * z : ℝ) : ℂ))) := by
  have hF : Continuous (Function.uncurry fun (y z : ℝ) =>
      (z : ℂ) * (Real.exp (-z ^ 2 / 2) : ℂ) * Complex.exp (-Complex.I * ((x * y * z : ℝ) : ℂ))) := by
    fun_prop
  have hswap : ∫ y in (0 : ℝ)..yJ, ∫ z in (-zK)..zK,
      (z : ℂ) * (Real.exp (-z ^ 2 / 2) : ℂ) * Complex.exp (-Complex.I * ((x * y * z : ℝ) : ℂ)) =
      ∫ z in (-zK)..zK, ∫ y in (0 : ℝ)..yJ,
        (z : ℂ) * (Real.exp (-z ^ 2 / 2) : ℂ) * Complex.exp (-Complex.I * ((x * y * z : ℝ) : ℂ)) := by
    simp_rw [intervalIntegral.integral_of_le (neg_le_self hz)]
    refine intervalIntegral_integral_swap ?_
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.Ioc_subset_Icc_self)
  unfold gFun
  rw [hswap]
  simp_rw [inner_y hx yJ]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hs := sqrt_two_pi_ne
  field_simp

/-- `∫_ℝ G = ∫_{(−∞,−a]} G + ∫_{−a}^{a} G + ∫_{(a,∞)} G`. -/
lemma integral_split3 {G : ℝ → ℂ} (hG : Integrable G) (a : ℝ) :
    ∫ z, G z = (∫ z in Set.Iic (-a), G z) + (∫ z in (-a)..a, G z) + ∫ z in Set.Ioi a, G z := by
  have h1 := intervalIntegral.integral_Iic_sub_Iic (f := G) (a := -a) (b := a) (μ := volume)
    hG.integrableOn hG.integrableOn
  have h2 := intervalIntegral.integral_Iic_add_Ioi (f := G) (b := a) (μ := volume)
    hG.integrableOn hG.integrableOn
  rw [← h2, ← h1]
  ring

/-- The two tails of `e^{−z²/2}` are equal. -/
lemma tail_neg (a : ℝ) :
    ∫ z in Set.Iic (-a), Real.exp (-z ^ 2 / 2) = ∫ z in Set.Ioi a, Real.exp (-z ^ 2 / 2) := by
  rw [← integral_comp_neg_Ioi]
  simp

/-- `‖∫_s e^{−z²/2}(1 − p(z))‖ ≤ 2∫_s e^{−z²/2}` for a phase `p` of modulus `1`. -/
lemma norm_setIntegral_le_two {s : Set ℝ} (ω : ℝ) :
    ‖∫ z in s, (Real.exp (-z ^ 2 / 2) : ℂ) * (1 - Complex.exp (-Complex.I * ((ω * z : ℝ) : ℂ)))‖ ≤
      2 * ∫ z in s, Real.exp (-z ^ 2 / 2) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => norm_nonneg _)
    (integrable_gauss.const_mul 2).integrableOn (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_one, show -Complex.I * ((ω * z : ℝ) : ℂ) = ((-(ω * z) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
  norm_num

lemma integrable_gauss_one_sub (ω : ℝ) :
    Integrable (fun z : ℝ => (Real.exp (-z ^ 2 / 2) : ℂ) *
      (1 - Complex.exp (-Complex.I * ((ω * z : ℝ) : ℂ)))) := by
  have h1 : Integrable (fun z : ℝ => (Real.exp (-z ^ 2 / 2) : ℂ)) := integrable_gauss.ofReal
  have h2 : Integrable (fun z : ℝ => (Real.exp (-z ^ 2 / 2) : ℂ) *
      Complex.exp (-Complex.I * ((ω * z : ℝ) : ℂ))) := by
    simp_rw [qF_eq]
    exact integrable_qF ω
  refine (h1.sub h2).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply]
  ring

/-- **`CKS` (23)–(27)**: `|g(x) − 1/x| ≤ (1/|x|)(e^{−(xy_J)²/2} + 2e^{−z_K²/2})` for `x ≠ 0`, `z_K ≥ 0`. -/
lemma gFun_sub_le {x : ℝ} (hx : x ≠ 0) (yJ : ℝ) {zK : ℝ} (hz : 0 ≤ zK) :
    ‖gFun yJ zK x - ((x⁻¹ : ℝ) : ℂ)‖ ≤
      |x|⁻¹ * (Real.exp (-(x * yJ) ^ 2 / 2) + 2 * Real.exp (-zK ^ 2 / 2)) := by
  set G : ℝ → ℂ := fun z => (Real.exp (-z ^ 2 / 2) : ℂ) *
    (1 - Complex.exp (-Complex.I * (((x * yJ) * z : ℝ) : ℂ))) with hGdef
  have hG := integrable_gauss_one_sub (x * yJ)
  have hsplit := integral_split3 hG zK
  -- `∫ G = √(2π) − √(2π) e^{−(xy_J)²/2}`
  have hint : ∫ z, G z = (Real.sqrt (2 * Real.pi) : ℂ) -
      (Real.sqrt (2 * Real.pi) : ℂ) * (Real.exp (-(x * yJ) ^ 2 / 2) : ℂ) := by
    have h1 : Integrable (fun z : ℝ => (Real.exp (-z ^ 2 / 2) : ℂ)) := integrable_gauss.ofReal
    have h2 : Integrable (fun z : ℝ => (Real.exp (-z ^ 2 / 2) : ℂ) *
        Complex.exp (-Complex.I * (((x * yJ) * z : ℝ) : ℂ))) := by
      simp_rw [qF_eq]
      exact integrable_qF (x * yJ)
    have e : G = fun z => (Real.exp (-z ^ 2 / 2) : ℂ) -
        (Real.exp (-z ^ 2 / 2) : ℂ) * Complex.exp (-Complex.I * (((x * yJ) * z : ℝ) : ℂ)) := by
      funext z
      simp only [hGdef]
      ring
    rw [e, integral_sub h1 h2, integral_gauss_phase, integral_complex_ofReal, integral_gauss]
  rw [gFun_eq hx yJ hz]
  have hT := gauss_tail hz
  have hnI := norm_setIntegral_le_two (s := Set.Iic (-zK)) (x * yJ)
  have hnO := norm_setIntegral_le_two (s := Set.Ioi zK) (x * yJ)
  rw [tail_neg] at hnI
  have hs := sqrt_two_pi_pos
  have hxa : 0 < |x| := abs_pos.2 hx
  -- the interval integral in terms of the whole line and the tails
  have hmid : ∫ z in (-zK)..zK, (Real.exp (-z ^ 2 / 2) : ℂ) *
      (1 - Complex.exp (-Complex.I * ((x * yJ * z : ℝ) : ℂ))) =
      ((Real.sqrt (2 * Real.pi) : ℂ) - (Real.sqrt (2 * Real.pi) : ℂ) * (Real.exp (-(x * yJ) ^ 2 / 2) : ℂ)) -
        (∫ z in Set.Iic (-zK), G z) - ∫ z in Set.Ioi zK, G z := by
    rw [← hint, hsplit]
    ring
  rw [hmid]
  have hdiff : 1 / ((Real.sqrt (2 * Real.pi) : ℂ) * x) *
      (((Real.sqrt (2 * Real.pi) : ℂ) - (Real.sqrt (2 * Real.pi) : ℂ) * (Real.exp (-(x * yJ) ^ 2 / 2) : ℂ)) -
        (∫ z in Set.Iic (-zK), G z) - ∫ z in Set.Ioi zK, G z) - ((x⁻¹ : ℝ) : ℂ) =
      1 / ((Real.sqrt (2 * Real.pi) : ℂ) * x) *
        (-((Real.sqrt (2 * Real.pi) : ℂ) * (Real.exp (-(x * yJ) ^ 2 / 2) : ℂ)) -
          (∫ z in Set.Iic (-zK), G z) - ∫ z in Set.Ioi zK, G z) := by
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have := sqrt_two_pi_ne
    push_cast
    field_simp
    ring
  rw [hdiff, norm_mul]
  have hc : ‖1 / ((Real.sqrt (2 * Real.pi) : ℂ) * x)‖ = 1 / (Real.sqrt (2 * Real.pi) * |x|) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs.le,
      Real.norm_eq_abs]
  rw [hc]
  have hb : ‖-((Real.sqrt (2 * Real.pi) : ℂ) * (Real.exp (-(x * yJ) ^ 2 / 2) : ℂ)) -
      (∫ z in Set.Iic (-zK), G z) - ∫ z in Set.Ioi zK, G z‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp (-(x * yJ) ^ 2 / 2) +
        2 * (Real.sqrt (2 * Real.pi) / 2 * Real.exp (-zK ^ 2 / 2)) +
        2 * (Real.sqrt (2 * Real.pi) / 2 * Real.exp (-zK ^ 2 / 2)) := by
    have h0 : ‖-((Real.sqrt (2 * Real.pi) : ℂ) * (Real.exp (-(x * yJ) ^ 2 / 2) : ℂ))‖ =
        Real.sqrt (2 * Real.pi) * Real.exp (-(x * yJ) ^ 2 / 2) := by
      rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs.le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have hI : ‖∫ z in Set.Iic (-zK), G z‖ ≤ 2 * (Real.sqrt (2 * Real.pi) / 2 * Real.exp (-zK ^ 2 / 2)) :=
      hnI.trans (by linarith)
    have hO : ‖∫ z in Set.Ioi zK, G z‖ ≤ 2 * (Real.sqrt (2 * Real.pi) / 2 * Real.exp (-zK ^ 2 / 2)) :=
      hnO.trans (by linarith)
    calc _ ≤ ‖-((Real.sqrt (2 * Real.pi) : ℂ) * (Real.exp (-(x * yJ) ^ 2 / 2) : ℂ)) -
            (∫ z in Set.Iic (-zK), G z)‖ + ‖∫ z in Set.Ioi zK, G z‖ := norm_sub_le _ _
      _ ≤ ‖-((Real.sqrt (2 * Real.pi) : ℂ) * (Real.exp (-(x * yJ) ^ 2 / 2) : ℂ))‖ +
            ‖∫ z in Set.Iic (-zK), G z‖ + ‖∫ z in Set.Ioi zK, G z‖ := by
          gcongr
          exact norm_sub_le _ _
      _ ≤ _ := by rw [h0]; linarith
  calc 1 / (Real.sqrt (2 * Real.pi) * |x|) * ‖-((Real.sqrt (2 * Real.pi) : ℂ) *
        (Real.exp (-(x * yJ) ^ 2 / 2) : ℂ)) - (∫ z in Set.Iic (-zK), G z) - ∫ z in Set.Ioi zK, G z‖
      ≤ 1 / (Real.sqrt (2 * Real.pi) * |x|) * (Real.sqrt (2 * Real.pi) * Real.exp (-(x * yJ) ^ 2 / 2) +
        2 * (Real.sqrt (2 * Real.pi) / 2 * Real.exp (-zK ^ 2 / 2)) +
        2 * (Real.sqrt (2 * Real.pi) / 2 * Real.exp (-zK ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = |x|⁻¹ * (Real.exp (-(x * yJ) ^ 2 / 2) + 2 * Real.exp (-zK ^ 2 / 2)) := by
        field_simp
        ring

/-! ## The arithmetic of the choices -/

/-- On the range of R3, with `L = log(κ/ε)` and `M = log(16κ/ε)`: `log 2 < L ≤ M ≤ 5L`, `1 ≤ M`, and
`e^{−M} = ε/(16κ)`. -/
lemma logs {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    Real.log 2 < Real.log (κ / ε) ∧ Real.log (κ / ε) ≤ Real.log (16 * κ / ε) ∧
      Real.log (16 * κ / ε) ≤ 5 * Real.log (κ / ε) ∧ 1 ≤ Real.log (16 * κ / ε) ∧
      Real.exp (-Real.log (16 * κ / ε)) = ε / (16 * κ) := by
  have hκ0 : 0 < κ := by linarith
  have hke : 2 < κ / ε := by
    rw [lt_div_iff₀ hε]
    linarith
  have hL : Real.log 2 < Real.log (κ / ε) := Real.log_lt_log (by norm_num) hke
  have hsplit : Real.log (16 * κ / ε) = 4 * Real.log 2 + Real.log (κ / ε) := by
    rw [show 16 * κ / ε = 2 ^ 4 * (κ / ε) by ring, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    norm_num
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · rw [hsplit]
    linarith
  · rw [hsplit]
    linarith
  · rw [hsplit]
    have := Real.log_two_gt_d9
    linarith
  · rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp

/-- Membership in `D_κ`: `1/κ ≤ |x| ≤ 1`. -/
lemma abs_bounds {κ x : ℝ} (hκ : 1 ≤ κ) (hx : x ∈ domainD κ) : 1 / κ ≤ |x| ∧ |x| ≤ 1 := by
  have h0 : 0 < 1 / κ := by positivity
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_neg (by linarith)]
    constructor <;> linarith
  · rw [abs_of_pos (by linarith)]
    exact ⟨h1, h2⟩

lemma sqrt_le_four_sqrt {M L : ℝ} (hL : 0 ≤ L) (h : M ≤ 5 * L) : Real.sqrt (2 * M) ≤ 4 * Real.sqrt L := by
  rw [show 4 * Real.sqrt L = Real.sqrt (16 * L) by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
  exact Real.sqrt_le_sqrt (by linarith)

/-- **`CKS` Lemma 12**, with `y_J = κ√(2M)`, `z_K = √(2M)`, `M = log(16κ/ε)` and `C = 4`. -/
theorem lemma12 : Lemma12 := by
  refine ⟨4, by norm_num, fun κ ε hκ hε hε2 => ?_⟩
  obtain ⟨hL2, hLM, hM5, hM1, hexp⟩ := logs hκ hε hε2
  have hκ0 : 0 < κ := by linarith
  have hL0 : 0 ≤ Real.log (κ / ε) := (Real.log_pos (by norm_num)).le.trans hL2.le
  have hM0 : 0 < Real.log (16 * κ / ε) := by linarith
  have hsq := sqrt_le_four_sqrt hL0 hM5
  have hsq2 : Real.sqrt (Real.log (κ / ε)) ≤ Real.sqrt (2 * Real.log (16 * κ / ε)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt (2 * Real.log (16 * κ / ε)) := Real.sqrt_nonneg _
  have hsL : 0 ≤ Real.sqrt (Real.log (κ / ε)) := Real.sqrt_nonneg _
  refine ⟨κ * Real.sqrt (2 * Real.log (16 * κ / ε)), Real.sqrt (2 * Real.log (16 * κ / ε)),
    by positivity, by positivity, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · calc κ * Real.sqrt (2 * Real.log (16 * κ / ε)) ≤ κ * (4 * Real.sqrt (Real.log (κ / ε))) :=
          mul_le_mul_of_nonneg_left hsq hκ0.le
      _ = 4 * (κ * Real.sqrt (Real.log (κ / ε))) := by ring
  · nlinarith
  · exact hsq
  · linarith
  · obtain ⟨hlo, hhi⟩ := abs_bounds hκ hx
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, abs_zero] at hlo
      have : 0 < 1 / κ := by positivity
      linarith
    refine (gFun_sub_le hx0 _ hs0).trans ?_
    have hsqM : Real.sqrt (2 * Real.log (16 * κ / ε)) ^ 2 = 2 * Real.log (16 * κ / ε) :=
      Real.sq_sqrt (by linarith)
    have hxk : 1 ≤ (x * κ) ^ 2 := by
      have h1 : 1 ≤ |x| * κ := by
        have := mul_le_mul_of_nonneg_right hlo hκ0.le
        rwa [div_mul_cancel₀ _ hκ0.ne'] at this
      rw [show (x * κ) ^ 2 = (|x| * κ) ^ 2 by rw [mul_pow, mul_pow, sq_abs]]
      exact one_le_pow₀ h1
    have e1 : Real.exp (-(x * (κ * Real.sqrt (2 * Real.log (16 * κ / ε)))) ^ 2 / 2) ≤
        Real.exp (-Real.log (16 * κ / ε)) := by
      apply Real.exp_le_exp.2
      have : (x * (κ * Real.sqrt (2 * Real.log (16 * κ / ε)))) ^ 2 =
          (x * κ) ^ 2 * Real.sqrt (2 * Real.log (16 * κ / ε)) ^ 2 := by
        ring
      rw [this, hsqM]
      nlinarith
    have e2 : Real.exp (-Real.sqrt (2 * Real.log (16 * κ / ε)) ^ 2 / 2) = Real.exp (-Real.log (16 * κ / ε)) := by
      rw [hsqM]
      ring_nf
    have hinv : |x|⁻¹ ≤ κ := by
      rw [inv_le_comm₀ (by linarith [show 0 < 1 / κ by positivity]) hκ0]
      rwa [one_div] at hlo
    rw [e2, hexp] at *
    calc |x|⁻¹ * (Real.exp (-(x * (κ * Real.sqrt (2 * Real.log (16 * κ / ε)))) ^ 2 / 2) +
          2 * (ε / (16 * κ)))
        ≤ κ * (ε / (16 * κ) + 2 * (ε / (16 * κ))) := by
          apply mul_le_mul hinv (by linarith) (by positivity) hκ0.le
      _ = 3 * ε / 16 := by field_simp; ring
      _ ≤ ε := by linarith
