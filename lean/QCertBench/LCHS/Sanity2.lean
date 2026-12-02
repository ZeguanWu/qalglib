import QCertBench.LCHS.Main

/-!
# LCHS: sanity checks that use the proof

`Sanity.lean` has the checks written before the freeze. Here:
* `eq3`: ALL23 Eq. (3), `∫ e^{−ikx}/(π(1+k²)) dk = e^{−x}` for `x ≥ 0`, as the case `A = 1`
  (`N = 1`) of `theorem1`. The source says Theorem 1 "can be viewed as a generalization" of
  Eq. (3); this checks that the formal statement specializes to it (reading R1 (b)).
* `pv_at_zero`: at `t = 0` the truncated principal values of Lemma 5 tend to `πI`, not `0`, so
  Lemma 5's conclusion is not trivially true and its hypothesis `t > 0` is needed.
-/

namespace QCertBench.LCHS

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exp_smul_one (z : ℂ) :
    NormedSpace.exp (z • (1 : Matrix ι ι ℂ)) = Complex.exp z • (1 : Matrix ι ι ℂ) := by
  rw [smul_one_eq_diagonal, Matrix.exp_diagonal, Pi.exp_def, smul_one_eq_diagonal,
    Complex.exp_eq_exp_ℂ]

/-- **ALL23 Eq. (3)** for `x ≥ 0`, from `theorem1` with `N = 1`, `A = 1`, `t = x`. -/
theorem eq3 (x : ℝ) (hx : 0 ≤ x) :
    ∫ k : ℝ, (cauchyWeight k : ℂ) * Complex.exp (-(Complex.I * k * x)) = Real.exp (-x) := by
  obtain ⟨-, h⟩ := theorem1 (ι := Unit) x (fun _ => (1 : ℂ) • (1 : Matrix Unit Unit ℂ))
    continuous_const (constScalar_hyps 1 (by simp) x).2 x ⟨hx, le_rfl⟩
  have hs := constScalar_sides (ι := Unit) (1 : ℂ)
  have e1 : (x : ℝ) • -((1 : ℂ) • (1 : Matrix Unit Unit ℂ)) = (-(x : ℂ)) • 1 := by
    rw [one_smul, ← Complex.coe_smul, smul_neg, neg_smul]
  have e2 : ∀ k : ℝ, (x : ℝ) • -(Complex.I • (((1 : ℂ).im : ℂ) • (1 : Matrix Unit Unit ℂ) +
      (k : ℂ) • (((1 : ℂ).re : ℂ) • 1))) = (-(Complex.I * k * x)) • 1 := by
    intro k
    simp only [Complex.one_im, Complex.one_re, Complex.ofReal_zero, Complex.ofReal_one, zero_smul,
      zero_add, one_smul]
    rw [← Complex.coe_smul]
    module
  rw [(hs 0 x).1, e1, exp_smul_one] at h
  simp_rw [fun k => (hs k x).2, e2, exp_smul_one, ← Complex.coe_smul, smul_smul] at h
  rw [integral_smul_const] at h
  have := congrArg (fun M : Matrix Unit Unit ℂ => M () ()) h
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at this
  rw [← this, Complex.ofReal_exp]
  push_cast
  rfl

/-- `∫_{−R}^{R} (1 + ik)⁻¹ dk = 2 arctan R`. -/
theorem integral_inv_one_add_I_mul (R : ℝ) :
    ∫ k in (-R)..R, (1 + Complex.I * k)⁻¹ = 2 * Real.arctan R := by
  have hpt : ∀ k : ℝ, (1 + Complex.I * k)⁻¹ =
      (((1 + k ^ 2)⁻¹ : ℝ) : ℂ) - Complex.I * ((k / (1 + k ^ 2) : ℝ) : ℂ) := by
    intro k
    have h1 : (1 : ℂ) + Complex.I * k ≠ 0 := one_add_I_mul_ne_zero k
    have h2 : (1 : ℂ) + (k : ℂ) ^ 2 ≠ 0 := by
      have : (0 : ℝ) < 1 + k ^ 2 := by positivity
      exact_mod_cast this.ne'
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hc1 : Continuous fun k : ℝ => (1 + k ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun k => by positivity
  have hc2 : Continuous fun k : ℝ => k / (1 + k ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) fun k => by positivity
  have hodd : ∫ k in (-R)..R, k / (1 + k ^ 2) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -R) (b := R) fun k : ℝ => k / (1 + k ^ 2)
    rw [neg_neg] at h
    simp only [neg_sq, neg_div] at h
    rw [intervalIntegral.integral_neg] at h
    linarith
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub (f := fun k : ℝ => (((1 + k ^ 2)⁻¹ : ℝ) : ℂ))
      (g := fun k : ℝ => Complex.I * ((k / (1 + k ^ 2) : ℝ) : ℂ))
      ((Complex.continuous_ofReal.comp hc1).intervalIntegrable _ _)
      ((continuous_const.mul (Complex.continuous_ofReal.comp hc2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hodd]
  have harc : ∫ k in (-R)..R, (1 + k ^ 2)⁻¹ = 2 * Real.arctan R := by
    have := integral_one_div_one_add_sq (a := -R) (b := R)
    simp only [one_div] at this
    rw [this, Real.arctan_neg]
    ring
  rw [harc]
  push_cast
  ring

/-- **At `t = 0` Lemma 5's conclusion fails**: the truncated principal values tend to `πI ≠ 0`. -/
theorem pv_at_zero [Nonempty ι] {H L : ℝ → Matrix ι ι ℂ} (hH : Continuous H)
    (hL : Continuous L) :
    Tendsto (pvTrunc H L 0) atTop (𝓝 ((Real.pi : ℂ) • (1 : Matrix ι ι ℂ))) ∧
      (Real.pi : ℂ) • (1 : Matrix ι ι ℂ) ≠ 0 := by
  have h0 : ∀ R, pvTrunc H L 0 R = ((2 * Real.arctan R : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    intro R
    have hk : ∀ k : ℝ, hamSim H L k 0 = 1 := fun k =>
      TORDERED.texp_self (continuous_simGen hH hL k) 0
    rw [pvTrunc]
    simp_rw [hk]
    rw [intervalIntegral.integral_smul_const, integral_inv_one_add_I_mul]
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · rw [show pvTrunc H L 0 = fun R => ((2 * Real.arctan R : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) from
      funext h0]
    have h1 : Tendsto (fun R : ℝ => 2 * Real.arctan R) atTop (𝓝 (2 * (Real.pi / 2))) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 2
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp h1).smul_const (1 : Matrix ι ι ℂ)
    have h3 : Tendsto (fun R : ℝ => ((2 * Real.arctan R : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) atTop
        (𝓝 (((2 * (Real.pi / 2) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))) := h2
    rwa [show ((2 * (Real.pi / 2) : ℝ) : ℂ) = (Real.pi : ℂ) by push_cast; ring] at h3
  · intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := congrArg (fun M : Matrix ι ι ℂ => M i i) h
    simp [Real.pi_ne_zero] at this

end QCertBench.LCHS
