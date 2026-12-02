import QCertBench.LCHS.Analytic

/-!
# LCHS: the contour argument, ALL23 Lemmas 4 and 5

ALL23's proof of Lemma 4, (S2)–(S6), with Lemma 5's (S7) in place of Lemma 4's constant bound, as
the source presents Lemma 5:
* `pvTrunc_eq_axis`: (S2), `ω = ik`: `∫_{−R}^{R} (1 + ik)⁻¹ V(t; ik) dk` is the integral of
  `(i(1 + ω))⁻¹ V(t; ω)` along the imaginary axis from `−iR` to `iR` (CAUCHY's
  `matrixPathIntegral`);
* `pvTrunc_eq_arc`: (S3)–(S4), Cauchy's theorem on the half disc (`CAUCHY.HalfDisc`, with the
  analyticity of `Analytic`), parametrized by `θ ∈ [−π/2, π/2]`;
* `norm_arc_integrand_le`: on the half circle, `|Re^{iθ}/(1 + Re^{iθ})| ≤ 1` and (S7)
  `‖V(t, Re^{iθ})‖ ≤ e^{−tλ₀R cos θ}` (`Bounds.norm_texp_le_of_dissipative`, issue LCHS-3);
* `arc_estimate`: (S5)–(S6), the split of `[−π/2, π/2]` into `I = [−π/2 + θ₀, π/2 − θ₀]` and `J`
  with `θ₀ = min(1/√R, π/4)`: on `I`, `cos θ ≥ sin θ₀`; on `J`, the integrand is at most `1`;
* `tendsto_bound`: `R sin θ₀ ≥ 2√R/π` once `θ₀ = 1/√R`, so the bound tends to `0`;
* `norm_pvTrunc_le`: the bound holds with any rate `c ≤ λ₀t`, hence uniformly for `t ≥ δ` (used for
  issue LCHS-2 in `Theorem1`);
* `lemma5`, `lemma4`: the statement's `Lemma5` and `Lemma4` (Lemma 4 is the constant case at
  `t = 1`, `λ₀` the smallest eigenvalue of `L`).
-/

namespace QCertBench.LCHS

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
open QCertBench.TORDERED

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H L : ℝ → Matrix ι ι ℂ}

/-- `P_R(t) = ∫_{−R}^{R} (1 + ik)⁻¹ V(t; ik) dk`, the truncated principal value of (S8). -/
noncomputable def pvTrunc (H L : ℝ → Matrix ι ι ℂ) (t R : ℝ) : Matrix ι ι ℂ :=
  ∫ k in (-R)..R, (1 + Complex.I * k)⁻¹ • hamSim H L k t

/-- ALL23's integrand in `ω` after (S2): `(i(1 + ω))⁻¹ V(t; ω)`. -/
noncomputable def integrand (H L : ℝ → Matrix ι ι ℂ) (t : ℝ) (ω : ℂ) : Matrix ι ι ℂ :=
  (Complex.I * (1 + ω))⁻¹ • prop H L ω t

/-- ALL23's `θ₀ = min(1/√R, π/4)`. -/
noncomputable def theta0 (R : ℝ) : ℝ :=
  min (1 / Real.sqrt R) (Real.pi / 4)

theorem one_add_I_mul_ne_zero (k : ℝ) : (1 : ℂ) + Complex.I * k ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem continuous_pv_integrand (hH : Continuous H) (hL : Continuous L) {t : ℝ} (ht : 0 ≤ t) :
    Continuous fun k : ℝ => (1 + Complex.I * k)⁻¹ • hamSim H L k t := by
  refine Continuous.smul (f := fun k : ℝ => ((1 : ℂ) + Complex.I * k)⁻¹) ?_
    (continuous_hamSim_k hH hL ht)
  exact (by fun_prop : Continuous fun k : ℝ => (1 : ℂ) + Complex.I * k).inv₀
    one_add_I_mul_ne_zero

theorem differentiableOn_integrand (hH : Continuous H) (hL : Continuous L) {t : ℝ}
    (ht : 0 ≤ t) : DifferentiableOn ℂ (integrand H L t) {(-1 : ℂ)}ᶜ := by
  have h2 : DifferentiableOn ℂ (fun ω : ℂ => (Complex.I * (1 + ω))⁻¹) {(-1 : ℂ)}ᶜ :=
    fun ω hω => by
      have hne : Complex.I * (1 + ω) ≠ 0 := by
        refine mul_ne_zero Complex.I_ne_zero fun e => hω ?_
        simpa [eq_neg_iff_add_eq_zero, add_comm] using e
      exact (((differentiableAt_const _).mul
        ((differentiableAt_const _).add differentiableAt_id)).inv hne).differentiableWithinAt
  exact h2.smul (differentiable_prop hH hL ht).differentiableOn

theorem circleMap_re (R θ : ℝ) : (circleMap 0 R θ).re = R * Real.cos θ := by
  simp [circleMap, Complex.exp_ofReal_mul_I_re]

theorem circleMap_ne_neg_one {R θ : ℝ} (hR : 0 ≤ R) (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    circleMap 0 R θ ≠ -1 := by
  intro h
  have := congrArg Complex.re h
  rw [circleMap_re] at this
  have hc := Real.cos_nonneg_of_mem_Icc hθ
  norm_num at this
  nlinarith [mul_nonneg hR hc]

/-! ### (S2)–(S4) -/

/-- **(S2)**: the truncated integral over `k` is the integral along the imaginary axis. -/
theorem pvTrunc_eq_axis (hH : Continuous H) (hL : Continuous L) {t R : ℝ} (ht : 0 ≤ t)
    (hR : 0 ≤ R) :
    pvTrunc H L t R =
      CAUCHY.matrixPathIntegral (fun s : ℝ => (s : ℂ) * Complex.I) (-R) R (integrand H L t) := by
  have hγ : CAUCHY.IsPiecewiseC1 (fun s : ℝ => (s : ℂ) * Complex.I) (-R) R :=
    .piece (by linarith) ((Complex.ofRealCLM.contDiff).mul contDiff_const).contDiffOn
  have hcont : ContinuousOn (fun s : ℝ => integrand H L t ((s : ℂ) * Complex.I)) (Icc (-R) R) := by
    refine ((differentiableOn_integrand hH hL ht).continuousOn.comp
      (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * Complex.I).continuousOn ?_)
    intro s _ h
    rw [mem_singleton_iff] at h
    have := congrArg Complex.re h
    simp at this
  rw [CAUCHY.matrixPathIntegral_eq_integral hγ hcont, pvTrunc]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hd : deriv (fun s : ℝ => (s : ℂ) * Complex.I) s = Complex.I := by
    have := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
    simpa using this.deriv
  simp only [hd, integrand, smul_smul]
  rw [show (s : ℂ) * Complex.I = Complex.I * s from mul_comm _ _, prop_I_mul, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero, one_mul]

/-- **(S3)–(S4)**: Cauchy's theorem moves the axis to the half circle `θ ↦ Re^{iθ}`. -/
theorem pvTrunc_eq_arc (hH : Continuous H) (hL : Continuous L) {t R : ℝ} (ht : 0 ≤ t)
    (hR : 0 < R) :
    pvTrunc H L t R = ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      (circleMap 0 R θ * Complex.I) • integrand H L t (circleMap 0 R θ) := by
  have hsub : {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R} ⊆ {(-1 : ℂ)}ᶜ := by
    rintro z ⟨hz, _⟩ e
    rw [mem_singleton_iff] at e
    rw [e] at hz
    norm_num at hz
  have hγ : CAUCHY.IsPiecewiseC1 (circleMap 0 R) (-(Real.pi / 2)) (Real.pi / 2) :=
    .piece (by linarith [Real.pi_pos]) (contDiff_circleMap 0 R).contDiffOn
  have hcont : ContinuousOn (fun θ => integrand H L t (circleMap 0 R θ))
      (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    (differentiableOn_integrand hH hL ht).continuousOn.comp
      (continuous_circleMap 0 R).continuousOn fun θ hθ => circleMap_ne_neg_one hR.le hθ
  rw [pvTrunc_eq_axis hH hL ht hR.le,
    CAUCHY.halfDisc (m := ι) (n := ι) _ isOpen_compl_singleton (integrand H L t)
      (entrywiseAnalytic_integrand hH hL ht) R hR hsub,
    CAUCHY.matrixPathIntegral_eq_integral hγ hcont]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [deriv_circleMap]

/-! ### (S5)–(S7) -/

/-- On the half circle: `|Re^{iθ}/(1 + Re^{iθ})| ≤ 1` and (S7), so the integrand of (S4) is at
most `e^{−cR cos θ}` for any `0 ≤ c ≤ λ₀t`. -/
theorem norm_arc_integrand_le (hH : Continuous H) (hL : Continuous L) {lam0 t c R θ : ℝ}
    (ht : 0 ≤ t) (hR : 0 < R) (hherm : ∀ s ∈ Ioo 0 t, (H s).IsHermitian)
    (hpos : ∀ s ∈ Ioo 0 t, (L s - (lam0 : ℂ) • 1).PosSemidef) (_hc : 0 ≤ c) (hct : c ≤ lam0 * t)
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    ‖(circleMap 0 R θ * Complex.I) • integrand H L t (circleMap 0 R θ)‖ ≤
      Real.exp (-(c * R * Real.cos θ)) := by
  set z := circleMap 0 R θ with hz
  have hcos := Real.cos_nonneg_of_mem_Icc hθ
  have hre : z.re = R * Real.cos θ := circleMap_re R θ
  have hre0 : 0 ≤ z.re := by rw [hre]; exact mul_nonneg hR.le hcos
  have hne : 1 + z ≠ 0 := fun h => circleMap_ne_neg_one hR.le hθ (by
    rw [← hz]; linear_combination h)
  -- the scalar factor
  have hz1 : ‖z‖ ≤ ‖1 + z‖ := by
    have h2 : ‖z‖ ^ 2 ≤ ‖1 + z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  have hscal : ‖z * Complex.I‖ * ‖(Complex.I * (1 + z))⁻¹‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_inv, norm_mul, Complex.norm_I, one_mul]
    have hpos' : 0 < ‖1 + z‖ := norm_pos_iff.2 hne
    rw [← div_eq_mul_inv, div_le_one hpos']
    exact hz1
  -- (S7)
  have hV : ‖prop H L z t‖ ≤ Real.exp (-(c * R * Real.cos θ)) := by
    have h := norm_texp_le_of_dissipative (μ := lam0 * z.re) (continuous_gen hH hL z) ht
      fun s hs w => dissipative_gen (hherm s hs) (hpos s hs) hre0 w
    refine h.trans (Real.exp_le_exp.2 ?_)
    rw [hre]
    have : c * (R * Real.cos θ) ≤ lam0 * t * (R * Real.cos θ) :=
      mul_le_mul_of_nonneg_right hct (mul_nonneg hR.le hcos)
    nlinarith
  rw [integrand, smul_smul, norm_smul, norm_mul]
  calc ‖z * Complex.I‖ * ‖(Complex.I * (1 + z))⁻¹‖ * ‖prop H L z t‖
      ≤ 1 * Real.exp (-(c * R * Real.cos θ)) :=
        mul_le_mul hscal hV (norm_nonneg _) zero_le_one
    _ = Real.exp (-(c * R * Real.cos θ)) := one_mul _

theorem theta0_pos {R : ℝ} (hR : 0 < R) : 0 < theta0 R :=
  lt_min (by positivity) (by positivity)

theorem theta0_le (R : ℝ) : theta0 R ≤ Real.pi / 4 :=
  min_le_right _ _

/-- **(S5)–(S6)**: with `θ₀ = min(1/√R, π/4)`, if `‖F θ‖ ≤ e^{−a cos θ}` on `[−π/2, π/2]`
(`a ≥ 0`), then `‖∫ F‖ ≤ π e^{−a sin θ₀} + 2θ₀`. -/
theorem arc_estimate {F : ℝ → Matrix ι ι ℂ} {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (hF : ContinuousOn F (Icc (-(Real.pi / 2)) (Real.pi / 2)))
    (hb : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ‖F θ‖ ≤ Real.exp (-(a * Real.cos θ))) :
    ‖∫ θ in (-(Real.pi / 2))..(Real.pi / 2), F θ‖ ≤
      Real.pi * Real.exp (-(a * Real.sin (theta0 R))) + 2 * theta0 R := by
  set θ₀ := theta0 R with hθ₀
  have h0 : 0 < θ₀ := theta0_pos hR
  have h1 : θ₀ ≤ Real.pi / 4 := theta0_le R
  have hpi := Real.pi_pos
  set p₁ := -(Real.pi / 2) with hp₁
  set p₂ := -(Real.pi / 2) + θ₀ with hp₂
  set p₃ := Real.pi / 2 - θ₀ with hp₃
  set p₄ := Real.pi / 2 with hp₄
  have h12 : p₁ ≤ p₂ := by linarith
  have h23 : p₂ ≤ p₃ := by linarith
  have h34 : p₃ ≤ p₄ := by linarith
  have hint : ∀ a b, p₁ ≤ a → a ≤ b → b ≤ p₄ → IntervalIntegrable F volume a b :=
    fun a b ha hab hb => (hF.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint p₁ p₂ le_rfl h12 (by linarith))
      (hint p₂ p₄ h12 (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hint p₂ p₃ h12 h23 (by linarith))
      (hint p₃ p₄ (by linarith) h34 le_rfl)]
  have hmem : ∀ θ ∈ uIoc p₁ p₄, θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun θ hθ => by
    rw [uIoc_of_le (by linarith)] at hθ
    exact ⟨hθ.1.le, hθ.2⟩
  have hle1 : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ‖F θ‖ ≤ 1 := fun θ hθ =>
    (hb θ hθ).trans (by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg ha (Real.cos_nonneg_of_mem_Icc hθ))
  -- the two pieces of `J`
  have eJ1 : ‖∫ θ in p₁..p₂, F θ‖ ≤ 1 * |p₂ - p₁| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => hle1 θ (by
      rw [uIoc_of_le h12] at hθ
      exact ⟨hθ.1.le, by linarith [hθ.2]⟩)
  have eJ2 : ‖∫ θ in p₃..p₄, F θ‖ ≤ 1 * |p₄ - p₃| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => hle1 θ (by
      rw [uIoc_of_le h34] at hθ
      exact ⟨by linarith [hθ.1], hθ.2⟩)
  -- the piece `I`: `cos θ ≥ sin θ₀`
  have eI : ‖∫ θ in p₂..p₃, F θ‖ ≤ Real.exp (-(a * Real.sin θ₀)) * |p₃ - p₂| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
    rw [uIoc_of_le h23] at hθ
    have hθ' : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    refine (hb θ hθ').trans (Real.exp_le_exp.2 ?_)
    have habs : |θ| ≤ Real.pi / 2 - θ₀ := abs_le.2 ⟨by linarith [hθ.1], hθ.2⟩
    have hcos : Real.sin θ₀ ≤ Real.cos θ := by
      rw [← Real.cos_abs, ← Real.cos_pi_div_two_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith) habs
    have := mul_le_mul_of_nonneg_left hcos ha
    linarith
  have hd1 : |p₂ - p₁| = θ₀ := by
    rw [abs_of_nonneg (by linarith)]
    ring
  have hd2 : |p₃ - p₂| ≤ Real.pi := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hd3 : |p₄ - p₃| = θ₀ := by
    rw [abs_of_nonneg (by linarith)]
    ring
  have he := Real.exp_pos (-(a * Real.sin θ₀))
  calc ‖(∫ θ in p₁..p₂, F θ) + ((∫ θ in p₂..p₃, F θ) + ∫ θ in p₃..p₄, F θ)‖
      ≤ ‖∫ θ in p₁..p₂, F θ‖ + (‖∫ θ in p₂..p₃, F θ‖ + ‖∫ θ in p₃..p₄, F θ‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ 1 * θ₀ + (Real.exp (-(a * Real.sin θ₀)) * Real.pi + 1 * θ₀) := by
        rw [hd1] at eJ1
        rw [hd3] at eJ2
        have := mul_le_mul_of_nonneg_left hd2 he.le
        linarith
    _ = Real.pi * Real.exp (-(a * Real.sin θ₀)) + 2 * θ₀ := by ring

/-- The bound tends to `0`: for `R ≥ 16/π²`, `θ₀ = 1/√R` and `R sin θ₀ ≥ 2√R/π` (as in (S5)). -/
theorem tendsto_bound {c : ℝ} (hc : 0 < c) :
    Tendsto (fun R => Real.pi * Real.exp (-(c * R * Real.sin (theta0 R))) + 2 * theta0 R) atTop
      (𝓝 0) := by
  have hpi := Real.pi_pos
  set g : ℝ → ℝ := fun R => Real.pi * Real.exp (-((2 * c / Real.pi) * Real.sqrt R)) +
    2 * (Real.sqrt R)⁻¹ with hg
  have hgt : Tendsto g atTop (𝓝 0) := by
    have hb : 0 < 2 * c / Real.pi := by positivity
    have h1 : Tendsto (fun R : ℝ => Real.exp (-((2 * c / Real.pi) * Real.sqrt R))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_id.const_mul_atTop hb).comp Real.tendsto_sqrt_atTop)
    have h2 : Tendsto (fun R : ℝ => (Real.sqrt R)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    simpa using (h1.const_mul Real.pi).add (h2.const_mul 2)
  refine squeeze_zero' (Eventually.of_forall fun R => ?_) ?_ hgt
  · have h0 : 0 ≤ theta0 R := by
      unfold theta0
      exact le_min (by positivity) (by positivity)
    positivity
  · filter_upwards [eventually_ge_atTop (16 / Real.pi ^ 2)] with R hR
    have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
    have hs : 0 < Real.sqrt R := Real.sqrt_pos.2 hR0
    have hsR : 4 / Real.pi ≤ Real.sqrt R := by
      rw [show 4 / Real.pi = Real.sqrt ((4 / Real.pi) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by rw [div_pow]; norm_num; exact hR)
    have hθ : theta0 R = 1 / Real.sqrt R := by
      unfold theta0
      refine min_eq_left ?_
      rw [div_le_div_iff₀ hs (by norm_num)]
      have : 4 ≤ Real.pi * Real.sqrt R := by
        have := mul_le_mul_of_nonneg_left hsR hpi.le
        rwa [mul_div_cancel₀ _ hpi.ne'] at this
      linarith
    have hsin : 2 / Real.pi * (1 / Real.sqrt R) ≤ Real.sin (1 / Real.sqrt R) := by
      refine Real.mul_le_sin (by positivity) ?_
      have := theta0_le R
      rw [hθ] at this
      linarith
    have hRs : R * (1 / Real.sqrt R) = Real.sqrt R := by
      rw [mul_one_div, div_eq_iff hs.ne']
      exact (Real.mul_self_sqrt hR0.le).symm
    have hkey : (2 * c / Real.pi) * Real.sqrt R ≤ c * R * Real.sin (theta0 R) := by
      rw [hθ]
      have := mul_le_mul_of_nonneg_left hsin (mul_nonneg hc.le hR0.le)
      calc (2 * c / Real.pi) * Real.sqrt R = c * R * (2 / Real.pi * (1 / Real.sqrt R)) := by
            rw [← hRs]
            field_simp
            exact (Real.sq_sqrt hR0.le).symm
        _ ≤ c * R * Real.sin (1 / Real.sqrt R) := this
    simp only [hg]
    rw [hθ, one_div]
    rw [hθ, one_div] at hkey
    gcongr

/-- **Lemma 5's estimate, uniform in the rate**: for `0 ≤ c ≤ λ₀t`,
`‖P_R(t)‖ ≤ π e^{−cR sin θ₀} + 2θ₀`. -/
theorem norm_pvTrunc_le (hH : Continuous H) (hL : Continuous L) {lam0 t c R : ℝ} (ht : 0 ≤ t)
    (hR : 0 < R) (hherm : ∀ s ∈ Ioo 0 t, (H s).IsHermitian)
    (hpos : ∀ s ∈ Ioo 0 t, (L s - (lam0 : ℂ) • 1).PosSemidef) (hc : 0 ≤ c) (hct : c ≤ lam0 * t) :
    ‖pvTrunc H L t R‖ ≤
      Real.pi * Real.exp (-(c * R * Real.sin (theta0 R))) + 2 * theta0 R := by
  rw [pvTrunc_eq_arc hH hL ht hR]
  have hcont : ContinuousOn (fun θ => (circleMap 0 R θ * Complex.I) •
      integrand H L t (circleMap 0 R θ)) (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
    refine ContinuousOn.smul ((continuous_circleMap 0 R).mul continuous_const).continuousOn ?_
    exact (differentiableOn_integrand hH hL ht).continuousOn.comp
      (continuous_circleMap 0 R).continuousOn fun θ hθ => circleMap_ne_neg_one hR.le hθ
  have h := arc_estimate (a := c * R) (mul_nonneg hc hR.le) hR hcont fun θ hθ =>
    (norm_arc_integrand_le hH hL ht hR hherm hpos hc hct hθ).trans_eq (by ring_nf)
  simpa [mul_assoc] using h

/-- **Lemma 5's limit**: for `t > 0` and `λ₀ > 0`, `P_R(t) → 0`. -/
theorem tendsto_pvTrunc (hH : Continuous H) (hL : Continuous L) {lam0 t : ℝ} (ht : 0 < t)
    (hlam : 0 < lam0) (hherm : ∀ s ∈ Ioo 0 t, (H s).IsHermitian)
    (hpos : ∀ s ∈ Ioo 0 t, (L s - (lam0 : ℂ) • 1).PosSemidef) :
    Tendsto (pvTrunc H L t) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_bound (mul_pos hlam ht))
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact norm_pvTrunc_le hH hL ht.le hR hherm hpos (mul_pos hlam ht).le le_rfl

/-! ### The statement's Lemmas 5 and 4 -/

theorem lemma5 : Lemma5 ι := by
  intro T H L hH hL hherm lam0 hlam hpos t ht
  refine ⟨fun R => (continuous_pv_integrand hH hL ht.1.le).intervalIntegrable _ _, ?_⟩
  have hsub : ∀ s ∈ Ioo 0 t, s ∈ Ioc 0 T := fun s hs => ⟨hs.1, hs.2.le.trans ht.2⟩
  exact tendsto_pvTrunc hH hL ht.1 hlam (fun s hs => (hherm s (hsub s hs)).1)
    (fun s hs => hpos s (hsub s hs))

/-- `L ≻ 0` gives `L ⪰ λ₀ > 0`, with `λ₀` the smallest eigenvalue (ALL23's "denote by `λ₀ > 0`
the smallest eigenvalue of `L`"). -/
theorem exists_posSemidef_sub_of_posDef {L : Matrix ι ι ℂ} (hL : L.PosDef) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ (L - (lam0 : ℂ) • 1).PosSemidef := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, one_pos, ?_⟩
    have : L - ((1 : ℝ) : ℂ) • 1 = 0 := Subsingleton.elim _ _
    rw [this]
    exact PosSemidef.zero
  · set ev := hL.1.eigenvalues with hev
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ ev Finset.univ_nonempty
    refine ⟨ev i₀, hL.eigenvalues_pos i₀, ?_⟩
    set U : Matrix ι ι ℂ := (hL.1.eigenvectorUnitary : Matrix ι ι ℂ) with hU
    have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hL.1.eigenvectorUnitary.2
    have hspec : L = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * star U := by
      conv_lhs => rw [hL.1.spectral_theorem]
      rfl
    have hdiag : Matrix.diagonal (fun i => ((ev i - ev i₀ : ℝ) : ℂ)) =
        Matrix.diagonal (RCLike.ofReal ∘ ev) - ((ev i₀ : ℝ) : ℂ) • 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    have heq : L - ((ev i₀ : ℝ) : ℂ) • 1 =
        U * Matrix.diagonal (fun i => ((ev i - ev i₀ : ℝ) : ℂ)) * Uᴴ := by
      rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        ← Matrix.star_eq_conjTranspose, hUU, ← hspec]
    rw [heq]
    refine PosSemidef.mul_mul_conjTranspose_same (PosSemidef.diagonal fun i => ?_) U
    simp only [Pi.zero_apply]
    exact Complex.zero_le_real.2 (sub_nonneg.2 (hi₀ i (Finset.mem_univ i)))

theorem lemma4 : Lemma4 ι := by
  intro H L hH hL
  obtain ⟨lam0, hlam, hpos⟩ := exists_posSemidef_sub_of_posDef hL
  have hk : ∀ k : ℝ, NormedSpace.exp (-(Complex.I • (H + (k : ℂ) • L))) =
      hamSim (fun _ => H) (fun _ => L) k 1 := by
    intro k
    rw [hamSim]
    have := TORDERED.constantCase (ι := ι) (-(Complex.I • (H + (k : ℂ) • L))) 0 1
    rw [this]
    simp
  simp_rw [hk]
  exact lemma5 1 (fun _ => H) (fun _ => L) continuous_const continuous_const
    (fun _ _ => ⟨hH, hL.1⟩) lam0 hlam (fun _ _ => hpos) 1 ⟨one_pos, le_rfl⟩

end QCertBench.LCHS
