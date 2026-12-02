import QCertBench.RANDDEPHASE.Basic

/-!
# RANDDEPHASE: claims (D), (a), (b) and (d)

* `charFunForm`: (D), `Φ_τ(0) = 1` and `Φ_τ(ω) = (e^{iωτ} − 1)/(iωτ)`.
* `dephasing`: (a). Linearity from the integral's; density operators are kept because each
  `e^{−itH} ρ e^{itH}` is one (Hermiticity, the quadratic form and the trace pass through the
  integral); BKS09 Eq. (23) for the uniform time: `e^{−itH}|u⟩⟨v|e^{itH} = e^{i(F−E)t}|u⟩⟨v|`.
* `population`: (b), CXS14's "invariant up to a global phase": the integrand
  `⟨ψ|e^{−itH} ρ e^{itH}|ψ⟩ = ⟨ψ|ρ|ψ⟩` is constant.
* `uniformTime`: (d), the local derivation for the uniform time (issue SSO-1).
-/

namespace QCertBench.RANDDEPHASE

open Matrix MeasureTheory QCertBench.DENSITY QCertBench.SCHROD
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## (D) -/

/-- **(D)**: the closed form of `Φ_τ`. -/
theorem charFunForm : CharFunForm :=
  fun _ hτ => ⟨uniformCharFun_zero hτ, fun _ hω => uniformCharFun_eq hτ hω⟩

/-! ## (a) -/

lemma randEvol_add (H : Matrix ι ι ℂ) (τ : ℝ) (ρ σ : Matrix ι ι ℂ) :
    randEvol H τ (ρ + σ) = randEvol H τ ρ + randEvol H τ σ := by
  unfold randEvol
  rw [← smul_add, ← intervalIntegral.integral_add (intervalIntegrable_conjEvol H ρ 0 τ)
    (intervalIntegrable_conjEvol H σ 0 τ)]
  simp only [Matrix.mul_add, Matrix.add_mul]

lemma randEvol_smul (H : Matrix ι ι ℂ) (τ : ℝ) (c : ℂ) (ρ : Matrix ι ι ℂ) :
    randEvol H τ (c • ρ) = c • randEvol H τ ρ := by
  unfold randEvol
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [intervalIntegral.integral_smul, smul_comm]

/-- **BKS09 Eq. (23)** for the uniform time: `R_{H,τ}(|u⟩⟨v|) = Φ_τ(F − E)|u⟩⟨v|`. -/
lemma randEvol_outer {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (τ : ℝ)
    {u v : EuclideanSpace ℂ ι} {E F : ℝ} (hu : mv H u = (E : ℂ) • u)
    (hv : mv H v = (F : ℂ) • v) :
    randEvol H τ (SVD.outer u v) = uniformCharFun τ (F - E) • SVD.outer u v := by
  have hpt : ∀ t : ℝ, DUHAMEL.evol H t * SVD.outer u v * DUHAMEL.evol H (-t) =
      Complex.exp (Complex.I * ((F - E : ℝ) : ℂ) * t) • SVD.outer u v := by
    intro t
    rw [mul_outer, outer_mul, conjTranspose_evol_neg hH, mv_evol_eigen hu, mv_evol_eigen hv,
      outer_smul_smul, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 2
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  unfold randEvol uniformCharFun
  simp_rw [hpt]
  rw [intervalIntegral.integral_smul_const, ← Complex.coe_smul, smul_smul]
  push_cast
  rfl

/-- `0 ≤ ⟨z, ρ z⟩` for positive semidefinite `ρ`. -/
lemma inner_mv_nonneg {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (z : EuclideanSpace ℂ ι) :
    0 ≤ ⟪z, mv ρ z⟫_ℂ := by
  rw [mv, LCHS.inner_toEuclideanCLM_self]
  exact (posSemidef_iff_dotProduct_mulVec.1 hρ).2 _

lemma intervalIntegrable_mv_conjEvol (H ρ : Matrix ι ι ℂ) (y : EuclideanSpace ℂ ι) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => mv (DUHAMEL.evol H t * ρ * DUHAMEL.evol H (-t)) y)
      volume a b :=
  ((LCHS.applyCLM y).continuous.comp (continuous_conjEvol H ρ)).intervalIntegrable a b

/-- The interval integral of a continuous function with values `≥ 0` in `ℂ` is `≥ 0`. -/
lemma integral_nonneg_complex {g : ℝ → ℂ} {τ : ℝ} (hτ : 0 ≤ τ) (hg : ∀ t, 0 ≤ g t) :
    0 ≤ ∫ t in (0 : ℝ)..τ, g t := by
  have hre : ∀ t, g t = ((g t).re : ℂ) := fun t =>
    Complex.ext (by simp) (by simp [(Complex.nonneg_iff.1 (hg t)).2.symm])
  have : (fun t => g t) = fun t => ((g t).re : ℂ) := funext hre
  rw [this, intervalIntegral.integral_ofReal]
  exact Complex.zero_le_real.2
    (intervalIntegral.integral_nonneg hτ fun t _ => (Complex.nonneg_iff.1 (hg t)).1)

/-- **(a)**: density operators go to density operators. -/
lemma isDensity_randEvol {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {τ : ℝ} (hτ : 0 < τ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensity ρ) : IsDensity (randEvol H τ ρ) := by
  obtain ⟨hpsd, htr⟩ := hρ
  refine ⟨posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun x => ?_⟩, ?_⟩
  · unfold randEvol
    rw [IsHermitian, conjTranspose_smul, star_trivial,
      conjTranspose_integral (intervalIntegrable_conjEvol H ρ 0 τ)]
    simp only [conjTranspose_mul, DUHAMEL.conjTranspose_evol hH, neg_neg, hpsd.1.eq,
      Matrix.mul_assoc]
  · set y : EuclideanSpace ℂ ι := WithLp.toLp 2 x
    have key : star x ⬝ᵥ (randEvol H τ ρ *ᵥ x) = ⟪y, mv (randEvol H τ ρ) y⟫_ℂ := by
      rw [mv, LCHS.inner_toEuclideanCLM_self]
    have hpt : ∀ t : ℝ, 0 ≤ ⟪y, mv (DUHAMEL.evol H t * ρ * DUHAMEL.evol H (-t)) y⟫_ℂ := by
      intro t
      rw [mv_mul, mv_mul, ← inner_mv_conjTranspose, DUHAMEL.conjTranspose_evol hH]
      exact inner_mv_nonneg hpsd _
    rw [key, mv_randEvol, inner_smul_right, inner_integral (intervalIntegrable_mv_conjEvol H ρ y 0 τ)]
    exact mul_nonneg (Complex.zero_le_real.2 (inv_nonneg.2 hτ.le))
      (integral_nonneg_complex hτ.le hpt)
  · unfold randEvol
    rw [trace_smul, trace_integral (intervalIntegrable_conjEvol H ρ 0 τ)]
    have hpt : ∀ t : ℝ, trace (DUHAMEL.evol H t * ρ * DUHAMEL.evol H (-t)) = 1 := fun t => by
      rw [trace_mul_comm, ← Matrix.mul_assoc, DUHAMEL.evol_neg_mul, Matrix.one_mul, htr]
    simp_rw [hpt]
    rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]

/-- **(a)** of block `randdephase`. -/
theorem dephasing : Dephasing ι := fun H τ hH hτ =>
  ⟨randEvol_add H τ, fun c ρ => randEvol_smul H τ c ρ, fun _ hρ => isDensity_randEvol hH hτ hρ,
    fun _ _ _ _ hu hv => randEvol_outer hH τ hu hv⟩

/-! ## (b) -/

/-- `e^{−isE} \overline{e^{−isE}} = 1`. -/
lemma exp_mul_conj_exp (s E : ℝ) :
    Complex.exp (-(Complex.I * s * E)) * (starRingEnd ℂ) (Complex.exp (-(Complex.I * s * E))) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have : (starRingEnd ℂ) (-(Complex.I * s * E)) = Complex.I * s * E := by
    simp [Complex.conj_ofReal]
  rw [this, neg_add_cancel, Complex.exp_zero]

/-- **(b)**: `⟨ψ|R_{H,τ}(ρ)|ψ⟩ = ⟨ψ|ρ|ψ⟩`. -/
lemma population_eq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {τ : ℝ} (hτ : 0 < τ)
    {ψ : EuclideanSpace ℂ ι} {E : ℝ} (hψ : mv H ψ = (E : ℂ) • ψ) (ρ : Matrix ι ι ℂ) :
    ⟪ψ, mv (randEvol H τ ρ) ψ⟫_ℂ = ⟪ψ, mv ρ ψ⟫_ℂ := by
  have hpt : ∀ t : ℝ, ⟪ψ, mv (DUHAMEL.evol H t * ρ * DUHAMEL.evol H (-t)) ψ⟫_ℂ =
      ⟪ψ, mv ρ ψ⟫_ℂ := by
    intro t
    rw [mv_mul, mv_mul, mv_evol_eigen hψ, map_smul, map_smul, inner_smul_right,
      ← inner_mv_conjTranspose, DUHAMEL.conjTranspose_evol hH, mv_evol_eigen hψ, inner_smul_left,
      ← mul_assoc, exp_mul_conj_exp, one_mul]
  rw [mv_randEvol, inner_smul_right, inner_integral (intervalIntegrable_mv_conjEvol H ρ ψ 0 τ)]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hτ.ne', Complex.ofReal_one, one_mul]

/-- **(b)** of block `randdephase`. -/
theorem population : Population ι := fun _ _ hH hτ _ _ _ hψ ρ => population_eq hH hτ hψ ρ

/-! ## (d) -/

/-- The mean of the uniform time on `[0, τ]` is `τ/2`. -/
lemma mean_uniform {τ : ℝ} (hτ : 0 < τ) : τ⁻¹ * (∫ t in (0 : ℝ)..τ, t) = τ / 2 := by
  rw [integral_id, show ((τ ^ 2 - 0 ^ 2) / 2 : ℝ) = τ * (τ / 2) by ring, ← mul_assoc,
    inv_mul_cancel₀ hτ.ne', one_mul]

/-- **(d)** of block `randdephase`: the uniform time on `[0, 2π/Δ]` (issue SSO-1). -/
theorem uniformTime : UniformTime := by
  refine ⟨fun τ hτ => ⟨fun ω hω => norm_uniformCharFun_le hτ hω, mean_uniform hτ⟩,
    fun Δ hΔ => ?_⟩
  have hτ : 0 < 2 * Real.pi / Δ := by positivity
  have h1 : ∀ ω : ℝ, ω ≠ 0 → ‖uniformCharFun (2 * Real.pi / Δ) ω‖ ≤ Δ / (Real.pi * |ω|) := by
    intro ω hω
    have h := norm_uniformCharFun_le hτ hω
    have hω' : |ω| ≠ 0 := abs_ne_zero.mpr hω
    have heq : 2 / (|ω| * (2 * Real.pi / Δ)) = Δ / (Real.pi * |ω|) := by
      field_simp
    rwa [heq] at h
  refine ⟨h1, fun ω hω => ?_, ?_⟩
  · have hω0 : ω ≠ 0 := by
      intro h
      rw [h, abs_zero] at hω
      linarith
    have hpos : 0 < Real.pi * |ω| := mul_pos Real.pi_pos (abs_pos.mpr hω0)
    calc ‖uniformCharFun (2 * Real.pi / Δ) ω‖ ≤ Δ / (Real.pi * |ω|) := h1 ω hω0
      _ ≤ 1 / Real.pi := by
        rw [div_le_div_iff₀ hpos Real.pi_pos]
        nlinarith [Real.pi_pos]
  · rw [mean_uniform hτ]
    ring

end

end QCertBench.RANDDEPHASE
