import QCertBench.QREJSAMP.Defs

/-!
# QREJSAMP: plane rotations

`exists_rot`: for unit vectors `a, b` of a finite-dimensional complex inner product space with
`⟨a, b⟩` real there is a unitary `R` with `Ra = b` and `‖x − Rx‖ ≤ ‖a − b‖‖x‖`. It is the rotation
of ORR13's proof of Lemma 2 (p. 7: "a rotation in the two-dimensional subspace
`span{|π⟩, V_{e_l}|π⟩}` and … identity on the orthogonal complement", with `‖I − R‖ = 2π_l`), and it
also gives the valid oracles used elsewhere (`R|0̄⟩ = |π^ξ⟩`).
-/

namespace QCertBench.QREJSAMP

open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A linear isometry of a finite-dimensional space, as a unitary. -/
def unitaryOfIsometry [FiniteDimensional ℂ E] (L : E →L[ℂ] E) (hL : ∀ x, ‖L x‖ = ‖x‖) :
    unitary (E →L[ℂ] E) :=
  Unitary.linearIsometryEquiv.symm
    (({ toLinearMap := (L : E →ₗ[ℂ] E), norm_map' := hL } : E →ₗᵢ[ℂ] E).toLinearIsometryEquiv rfl)

@[simp]
theorem unitaryOfIsometry_apply [FiniteDimensional ℂ E] (L : E →L[ℂ] E) (hL : ∀ x, ‖L x‖ = ‖x‖)
    (x : E) : (unitaryOfIsometry L hL : E →L[ℂ] E) x = L x :=
  rfl

/-- The rotation by the angle with cosine `c` and sine `s` in the plane of an orthonormal pair
`a, f` (`a ↦ ca + sf`, `f ↦ −sa + cf`), the identity on the orthogonal complement. -/
def planeRot (a f : E) (c s : ℝ) : E →L[ℂ] E :=
  1 + (((c - 1 : ℝ) : ℂ) • ((innerSL ℂ a).smulRight a + (innerSL ℂ f).smulRight f) +
    (s : ℂ) • ((innerSL ℂ a).smulRight f - (innerSL ℂ f).smulRight a))

theorem planeRot_apply (a f : E) (c s : ℝ) (x : E) :
    planeRot a f c s x = x + ((((c - 1 : ℝ) : ℂ) * ⟪a, x⟫_ℂ - (s : ℂ) * ⟪f, x⟫_ℂ) • a +
      (((c - 1 : ℝ) : ℂ) * ⟪f, x⟫_ℂ + (s : ℂ) * ⟪a, x⟫_ℂ) • f) := by
  simp only [planeRot, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  module

/-- The algebra of the rotation's coefficients. -/
theorem rot_alg (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (α β : ℂ) :
    ‖((c - 1 : ℝ) : ℂ) * α - (s : ℂ) * β‖ ^ 2 + ‖((c - 1 : ℝ) : ℂ) * β + (s : ℂ) * α‖ ^ 2 =
        (2 - 2 * c) * (‖α‖ ^ 2 + ‖β‖ ^ 2) ∧
      2 * ((((c - 1 : ℝ) : ℂ) * α - (s : ℂ) * β) * conj α +
          (((c - 1 : ℝ) : ℂ) * β + (s : ℂ) * α) * conj β).re +
        (‖((c - 1 : ℝ) : ℂ) * α - (s : ℂ) * β‖ ^ 2 + ‖((c - 1 : ℝ) : ℂ) * β + (s : ℂ) * α‖ ^ 2) =
        0 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  constructor
  · linear_combination (α.re ^ 2 + α.im ^ 2 + β.re ^ 2 + β.im ^ 2) * hcs
  · linear_combination (α.re ^ 2 + α.im ^ 2 + β.re ^ 2 + β.im ^ 2) * hcs

section Pair

variable {a f : E} (ha : ‖a‖ = 1) (hf : ‖f‖ = 1) (haf : ⟪a, f⟫_ℂ = 0)
include ha hf haf

theorem norm_sq_comb (u v : ℂ) : ‖u • a + v • f‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have h0 : ⟪u • a, v • f⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, haf, mul_zero, mul_zero]
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (u • a) (v • f) h0
  rw [sq, sq, sq, this, norm_smul, norm_smul, ha, hf]
  ring

omit ha hf haf in
theorem inner_comb (x : E) (u v : ℂ) :
    ⟪x, u • a + v • f⟫_ℂ = u * conj ⟪a, x⟫_ℂ + v * conj ⟪f, x⟫_ℂ := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_conj_symm, inner_conj_symm]

theorem bessel2 (x : E) : ‖⟪a, x⟫_ℂ‖ ^ 2 + ‖⟪f, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hon : Orthonormal ℂ ![a, f] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [inner_self_eq_norm_sq_to_K, ha, hf, haf, ← inner_conj_symm f a]
  have := hon.sum_inner_products_le (s := Finset.univ) x
  simpa [Fin.sum_univ_two] using this

theorem norm_planeRot {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (x : E) :
    ‖planeRot a f c s x‖ = ‖x‖ := by
  have hD := norm_sq_comb ha hf haf
    (((c - 1 : ℝ) : ℂ) * ⟪a, x⟫_ℂ - (s : ℂ) * ⟪f, x⟫_ℂ)
    (((c - 1 : ℝ) : ℂ) * ⟪f, x⟫_ℂ + (s : ℂ) * ⟪a, x⟫_ℂ)
  have hsq : ‖planeRot a f c s x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [planeRot_apply, @norm_add_sq ℂ, hD, inner_comb, RCLike.re_to_complex]
    have := (rot_alg c s hcs ⟪a, x⟫_ℂ ⟪f, x⟫_ℂ).2
    linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

theorem norm_sub_planeRot {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (x : E) :
    ‖x - planeRot a f c s x‖ ^ 2 ≤ (2 - 2 * c) * ‖x‖ ^ 2 := by
  have hc : c ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg (c - 1)]
  rw [planeRot_apply, sub_add_cancel_left, norm_neg, norm_sq_comb ha hf haf,
    (rot_alg c s hcs _ _).1]
  exact mul_le_mul_of_nonneg_left (bessel2 ha hf haf x) (by linarith)

end Pair

/-- **The rotation.** For unit `a, b` with `⟨a, b⟩` real, a unitary `R` with `Ra = b` and
`‖x − Rx‖ ≤ ‖a − b‖‖x‖` for every `x`. -/
theorem exists_rot [FiniteDimensional ℂ E] {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : (⟪a, b⟫_ℂ).im = 0) :
    ∃ R : unitary (E →L[ℂ] E), (R : E →L[ℂ] E) a = b ∧
      ∀ x, ‖x - (R : E →L[ℂ] E) x‖ ≤ ‖a - b‖ * ‖x‖ := by
  set c := (⟪a, b⟫_ℂ).re with hc
  have hab' : ⟪a, b⟫_ℂ = (c : ℂ) := Complex.ext rfl (by simpa using hab)
  have hsub : ‖a - b‖ ^ 2 = 2 - 2 * c := by
    rw [@norm_sub_sq ℂ, ha, hb, RCLike.re_to_complex, ← hc]; ring
  have hadd : ‖a + b‖ ^ 2 = 2 + 2 * c := by
    rw [@norm_add_sq ℂ, ha, hb, RCLike.re_to_complex, ← hc]; ring
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg ‖a - b‖]
  have hc2 : -1 ≤ c := by nlinarith [sq_nonneg ‖a + b‖]
  rcases hc1.lt_or_eq with hc1 | hc1
  swap
  · -- `b = a`
    have : a - b = 0 := by
      have h0 : ‖a - b‖ ^ 2 = 0 := by rw [hsub, hc1]; norm_num
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
    refine ⟨unitaryOfIsometry 1 (by simp), ?_, fun x => ?_⟩
    · simp [sub_eq_zero.1 this]
    · simp [mul_nonneg (norm_nonneg _) (norm_nonneg _)]
  rcases hc2.lt_or_eq with hc2 | hc2
  swap
  · -- `b = −a`
    have hb' : b = -a := by
      have : a + b = 0 := by
        have h0 : ‖a + b‖ ^ 2 = 0 := by rw [hadd, ← hc2]; norm_num
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
      exact eq_neg_of_add_eq_zero_right this
    refine ⟨unitaryOfIsometry (-1) (by simp), by simp [hb'], fun x => ?_⟩
    have h2 : ‖a - b‖ = 2 := by
      rw [hb', sub_neg_eq_add, ← two_smul ℂ a, norm_smul, ha]; norm_num
    simp only [unitaryOfIsometry_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.one_apply, sub_neg_eq_add, h2]
    rw [← two_smul ℂ x, norm_smul]
    norm_num
  -- the generic case
  set s := Real.sqrt (1 - c ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    rw [hs, Real.sq_sqrt (by nlinarith)]; ring
  set f : E := ((s : ℂ)⁻¹) • (b - (c : ℂ) • a) with hfdef
  have haa : ⟪a, a⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ha]; simp
  have haf : ⟪a, f⟫_ℂ = 0 := by
    rw [hfdef, inner_smul_right, inner_sub_right, inner_smul_right, hab', haa]; ring
  have hbs : b = (c : ℂ) • a + (s : ℂ) • f := by
    rw [hfdef, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hs0.ne'), one_smul]; abel
  have hf : ‖f‖ = 1 := by
    have h1 : ‖b - (c : ℂ) • a‖ ^ 2 = s ^ 2 := by
      rw [@norm_sub_sq ℂ, hb, norm_smul, ha, inner_smul_right, ← inner_conj_symm b a, hab']
      simp only [Complex.conj_ofReal, RCLike.re_to_complex, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_one]
      linear_combination (-1 : ℝ) * hcs
    have h2 : ‖b - (c : ℂ) • a‖ = s :=
      (sq_eq_sq₀ (norm_nonneg _) hs0.le).1 h1
    rw [hfdef, norm_smul, h2, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0,
      inv_mul_cancel₀ hs0.ne']
  refine ⟨unitaryOfIsometry (planeRot a f c s) (norm_planeRot ha hf haf hcs), ?_, fun x => ?_⟩
  · rw [unitaryOfIsometry_apply, planeRot_apply, haa, ← inner_conj_symm f a, haf, hbs]
    simp only [map_zero, mul_zero, sub_zero, mul_one, zero_add]
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    module
  · rw [unitaryOfIsometry_apply]
    have h1 := norm_sub_planeRot ha hf haf hcs x
    rw [← hsub] at h1
    have h2 : ‖x - planeRot a f c s x‖ ^ 2 ≤ (‖a - b‖ * ‖x‖) ^ 2 := by rw [mul_pow]; exact h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      two_ne_zero).1 h2

end

end QCertBench.QREJSAMP
