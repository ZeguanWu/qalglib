import QCertBench.SVROBUST.Dilation

/-!
# SVROBUST: the rotation `W`

GSLW's proof of Lemma 22 (p. 24): `W = [[√(1/(1+ε)) I, −√(ε/(1+ε)) I, 0, 0],
[√(ε/(1+ε)) I, √(1/(1+ε)) I, 0, 0], [0, 0, I, 0], [0, 0, 0, I]]` is unitary, `W†` is the rotation the
other way (`rot_star`), and `‖W − I‖ = √(2 − 2/√(1+ε)) ≤ √ε` (`norm_one_sub_rot`; the same for `W†`).
With `c = 1/√(1+ε)`, `s = √(ε/(1+ε))`, `‖(I − W)v‖² = ((1 − c)² + s²)(‖v₀‖² + ‖v₁‖²)` and
`(1 − c)² + s² = 2 − 2c ≤ ε`: with `t = √(1+ε) ≥ 1`, `2 − 2/t ≤ t² − 1` is `(t − 1)²(t + 2) ≥ 0`.
-/

namespace QCertBench.SVROBUST

open scoped InnerProductSpace
open QCertBench.QSVT

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-! ### The scalars -/

/-- `c = √(1/(1+ε)) = 1/√(1+ε)`. -/
def rc (ε : ℝ) : ℝ := (√(1 + ε))⁻¹

/-- `s = √(ε/(1+ε)) = √ε/√(1+ε)`. -/
def rs (ε : ℝ) : ℝ := √ε * (√(1 + ε))⁻¹

variable {ε : ℝ}

theorem rc_mul_rc (hε : 0 ≤ ε) : rc ε * rc ε = (1 + ε)⁻¹ := by
  rw [rc, ← mul_inv, Real.mul_self_sqrt (by linarith)]

theorem rs_mul_rs (hε : 0 ≤ ε) : rs ε * rs ε = ε * (1 + ε)⁻¹ := by
  rw [rs, show √ε * (√(1 + ε))⁻¹ * (√ε * (√(1 + ε))⁻¹) =
      (√ε * √ε) * ((√(1 + ε))⁻¹ * (√(1 + ε))⁻¹) by ring,
    Real.mul_self_sqrt hε, ← mul_inv, Real.mul_self_sqrt (by linarith)]

theorem rc_sq_add_rs_sq (hε : 0 ≤ ε) : rc ε * rc ε + rs ε * rs ε = 1 := by
  rw [rc_mul_rc hε, rs_mul_rs hε]
  have h : (1 + ε) ≠ 0 := by linarith
  field_simp

theorem rc_nonneg : 0 ≤ rc ε := inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- `2 − 2/√(1+ε) ≤ ε`, the print's `√(2 − 2/√(1+ε)) ≤ √ε` squared. -/
theorem two_sub_two_rc_le (hε : 0 ≤ ε) : 2 - 2 * rc ε ≤ ε := by
  have ht1 : 1 ≤ √(1 + ε) := Real.one_le_sqrt.mpr (by linarith)
  have htt : √(1 + ε) * √(1 + ε) = 1 + ε := Real.mul_self_sqrt (by linarith)
  set t := √(1 + ε) with ht
  have htpos : 0 < t := by linarith
  have hrc : rc ε = t⁻¹ := rfl
  rw [hrc, show 2 - 2 * t⁻¹ = (2 * t - 2) / t by field_simp, div_le_iff₀ htpos]
  have hcube : 0 ≤ (t - 1) ^ 2 * (t + 2) := mul_nonneg (sq_nonneg _) (by linarith)
  have he : ε = t * t - 1 := by linarith
  rw [he]
  nlinarith [hcube]

/-! ### `W` and `W†` -/

/-- `W` (GSLW p. 24): the rotation by `(c, s)` on the first two blocks, `I` on the others. -/
def rot (ε : ℝ) : F E →L[ℂ] F E :=
  blk ![(rc ε : ℂ) • LinearMap.proj 0 - (rs ε : ℂ) • LinearMap.proj 1,
    (rs ε : ℂ) • LinearMap.proj 0 + (rc ε : ℂ) • LinearMap.proj 1, LinearMap.proj 2,
    LinearMap.proj 3]

/-- `W†`: the rotation by `(c, −s)`. -/
def rotInv (ε : ℝ) : F E →L[ℂ] F E :=
  blk ![(rc ε : ℂ) • LinearMap.proj 0 + (rs ε : ℂ) • LinearMap.proj 1,
    -(rs ε : ℂ) • LinearMap.proj 0 + (rc ε : ℂ) • LinearMap.proj 1, LinearMap.proj 2,
    LinearMap.proj 3]

section Apply

variable (ε) (v : F E)

theorem rot_apply_zero : rot ε v 0 = (rc ε : ℂ) • v 0 - (rs ε : ℂ) • v 1 := by simp [rot, blk_apply]
theorem rot_apply_one : rot ε v 1 = (rs ε : ℂ) • v 0 + (rc ε : ℂ) • v 1 := by simp [rot, blk_apply]
theorem rot_apply_two : rot ε v 2 = v 2 := by simp [rot, blk_apply]
theorem rot_apply_three : rot ε v 3 = v 3 := by simp [rot, blk_apply]
theorem rotInv_apply_zero : rotInv ε v 0 = (rc ε : ℂ) • v 0 + (rs ε : ℂ) • v 1 := by
  simp [rotInv, blk_apply]
theorem rotInv_apply_one : rotInv ε v 1 = -(rs ε : ℂ) • v 0 + (rc ε : ℂ) • v 1 := by
  simp [rotInv, blk_apply]
theorem rotInv_apply_two : rotInv ε v 2 = v 2 := by simp [rotInv, blk_apply]
theorem rotInv_apply_three : rotInv ε v 3 = v 3 := by simp [rotInv, blk_apply]

end Apply

/-- `W ι y = (cy, sy, 0, 0)`, a vector of `low`. -/
theorem rot_emb_mem_low (y : E) : rot ε (emb y) ∈ low := by
  rw [mem_low, rot_apply_two, rot_apply_three]
  simp [emb_apply]

theorem rot_emb_zero (y : E) : rot ε (emb y) 0 = (rc ε : ℂ) • y := by
  simp [rot_apply_zero, emb_apply]

theorem rot_emb_one (y : E) : rot ε (emb y) 1 = (rs ε : ℂ) • y := by
  simp [rot_apply_one, emb_apply]

/-- `W† = ` the rotation the other way. -/
theorem star_rot : star (rot ε : F E →L[ℂ] F E) = rotInv ε := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  simp only [PiLp.inner_apply, Fin.sum_univ_four, rot_apply_zero, rot_apply_one, rot_apply_two,
    rot_apply_three, rotInv_apply_zero, rotInv_apply_one, rotInv_apply_two, rotInv_apply_three,
    inner_add_left, inner_add_right, inner_sub_right, inner_smul_left,
    inner_smul_right, map_neg, Complex.conj_ofReal]
  ring

theorem rot_aux (a b : ℂ) (h : a * a + b * b = 1) (u w : E) :
    a • (a • u - b • w) + b • (b • u + a • w) = u ∧
      -b • (a • u - b • w) + a • (b • u + a • w) = w ∧
      a • (a • u + b • w) - b • (-b • u + a • w) = u ∧
      b • (a • u + b • w) + a • (-b • u + a • w) = w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc _ = (a * a + b * b) • u := by module
      _ = u := by rw [h, one_smul]
  · calc _ = (a * a + b * b) • w := by module
      _ = w := by rw [h, one_smul]
  · calc _ = (a * a + b * b) • u := by module
      _ = u := by rw [h, one_smul]
  · calc _ = (a * a + b * b) • w := by module
      _ = w := by rw [h, one_smul]

theorem rotInv_mul_rot (hε : 0 ≤ ε) :
    rotInv ε * rot ε = (1 : F E →L[ℂ] F E) ∧ rot ε * rotInv ε = (1 : F E →L[ℂ] F E) := by
  have h : (rc ε : ℂ) * (rc ε : ℂ) + (rs ε : ℂ) * (rs ε : ℂ) = 1 := by
    exact_mod_cast rc_sq_add_rs_sq hε
  constructor
  · ext v i : 2
    show rotInv ε (rot ε v) i = v i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, rotInv_apply_zero, rot_apply_zero, rot_apply_one]
      exact (rot_aux _ _ h _ _).1
    · simp only [Fin.mk_one, Fin.isValue, rotInv_apply_one, rot_apply_zero, rot_apply_one]
      exact (rot_aux _ _ h _ _).2.1
    · simp [rotInv_apply_two, rot_apply_two]
    · simp [rotInv_apply_three, rot_apply_three]
  · ext v i : 2
    show rot ε (rotInv ε v) i = v i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, rot_apply_zero, rotInv_apply_zero, rotInv_apply_one]
      exact (rot_aux _ _ h _ _).2.2.1
    · simp only [Fin.mk_one, Fin.isValue, rot_apply_one, rotInv_apply_zero, rotInv_apply_one]
      exact (rot_aux _ _ h _ _).2.2.2
    · simp [rotInv_apply_two, rot_apply_two]
    · simp [rotInv_apply_three, rot_apply_three]

theorem rot_mem_unitary (hε : 0 ≤ ε) : (rot ε : F E →L[ℂ] F E) ∈ unitary (F E →L[ℂ] F E) := by
  rw [Unitary.mem_iff, star_rot]
  exact ⟨(rotInv_mul_rot hε).1, (rotInv_mul_rot hε).2⟩

theorem rotInv_mem_unitary (hε : 0 ≤ ε) : (rotInv ε : F E →L[ℂ] F E) ∈ unitary (F E →L[ℂ] F E) := by
  rw [← star_rot]
  exact Unitary.star_mem (rot_mem_unitary hε)

/-! ### `‖W − I‖ ≤ √ε` -/

/-- `‖au + bw‖² + ‖−bu + aw‖² = (a² + b²)(‖u‖² + ‖w‖²)` for real `a`, `b`. -/
theorem rot_norm (a b : ℝ) (u w : E) :
    ‖(a : ℂ) • u + (b : ℂ) • w‖ ^ 2 + ‖((-b : ℝ) : ℂ) • u + (a : ℂ) • w‖ ^ 2 =
      (a ^ 2 + b ^ 2) * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
  rw [@norm_add_sq ℂ, @norm_add_sq ℂ, norm_smul, norm_smul, norm_smul, norm_smul, inner_smul_left,
    inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.conj_ofReal, RCLike.re_to_complex,
    Complex.re_ofReal_mul, mul_pow, sq_abs]
  ring

/-- The bound of `‖(I − R)v‖` for a rotation `R` by `(c, ±s)`. -/
theorem norm_sq_rot_le (hε : 0 ≤ ε) {v : F E} {x0 x1 : E}
    (key : ‖x0‖ ^ 2 + ‖x1‖ ^ 2 = ((1 - rc ε) ^ 2 + rs ε ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) :
    ‖x0‖ ^ 2 + ‖x1‖ ^ 2 + ‖(0 : E)‖ ^ 2 + ‖(0 : E)‖ ^ 2 ≤
      ε * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 + ‖v 3‖ ^ 2) := by
  have hcs := rc_sq_add_rs_sq hε
  have h2 := two_sub_two_rc_le hε
  have hab : (1 - rc ε) ^ 2 + rs ε ^ 2 ≤ ε := by nlinarith
  have hn : 0 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by positivity
  rw [norm_zero, key]
  have h3 : 0 ≤ ε * (‖v 2‖ ^ 2 + ‖v 3‖ ^ 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hab hn]

/-- **`‖W − I‖ ≤ √ε`** (GSLW p. 24). -/
theorem norm_one_sub_rot (hε : 0 ≤ ε) : ‖(1 : F E →L[ℂ] F E) - rot ε‖ ≤ √ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hε, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four,
    Fin.sum_univ_four]
  have e : ∀ i, ((1 - rot (E := E) ε : F E →L[ℂ] F E) v) i = v i - rot ε v i := fun i => rfl
  have e0 : v 0 - rot ε v 0 = ((1 - rc ε : ℝ) : ℂ) • v 0 + (rs ε : ℂ) • v 1 := by
    rw [rot_apply_zero]; push_cast; module
  have e1 : v 1 - rot ε v 1 = ((-rs ε : ℝ) : ℂ) • v 0 + ((1 - rc ε : ℝ) : ℂ) • v 1 := by
    rw [rot_apply_one]; push_cast; module
  rw [e, e, e, e, e0, e1, rot_apply_two, rot_apply_three, sub_self, sub_self]
  exact norm_sq_rot_le hε (rot_norm _ _ _ _)

/-- **`‖W† − I‖ ≤ √ε`.** -/
theorem norm_one_sub_rotInv (hε : 0 ≤ ε) : ‖(1 : F E →L[ℂ] F E) - rotInv ε‖ ≤ √ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hε, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four,
    Fin.sum_univ_four]
  have e : ∀ i, ((1 - rotInv (E := E) ε : F E →L[ℂ] F E) v) i = v i - rotInv ε v i := fun i => rfl
  have e0 : v 0 - rotInv ε v 0 = ((1 - rc ε : ℝ) : ℂ) • v 0 + ((-rs ε : ℝ) : ℂ) • v 1 := by
    rw [rotInv_apply_zero]; push_cast; module
  have e1 : v 1 - rotInv ε v 1 = ((-(-rs ε) : ℝ) : ℂ) • v 0 + ((1 - rc ε : ℝ) : ℂ) • v 1 := by
    rw [rotInv_apply_one]; push_cast; module
  rw [e, e, e, e, e0, e1, rotInv_apply_two, rotInv_apply_three, sub_self, sub_self]
  refine norm_sq_rot_le hε ?_
  rw [rot_norm, neg_sq]

/-- `‖U − W†UW‖ ≤ ‖I − W†‖ + ‖I − W‖` for `‖U‖, ‖W†‖ ≤ 1`, in any normed ring. -/
theorem norm_sub_conj_le {R : Type*} [NormedRing R] {U W W' : R} (hU : ‖U‖ ≤ 1) (hW' : ‖W'‖ ≤ 1) :
    ‖U - W' * U * W‖ ≤ ‖1 - W'‖ + ‖1 - W‖ := by
  have e : U - W' * U * W = (1 - W') * U + W' * U * (1 - W) := by noncomm_ring
  rw [e]
  have h1 : ‖(1 - W') * U‖ ≤ ‖1 - W'‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hU)
  have h2 : ‖W' * U * (1 - W)‖ ≤ ‖1 - W‖ := by
    refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg W', norm_nonneg U])
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

end

end QCertBench.SVROBUST
