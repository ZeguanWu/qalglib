import QCertBench.PHASEREFL.Basic

/-!
# PHASEREFL: YLC's `R_φ(θ)`, Eqs. (8)–(9) and `SU(2)`

`cos(φ)Z + sin(φ)X = V diag(1, −1) V⁻¹` with the real rotation `V` by `φ/2`, so by Mathlib's
`Matrix.exp_conj` and `Matrix.exp_diagonal`,
`R_φ(θ) = exp(−i½θ(cos(φ)Z + sin(φ)X)) = V diag(e^{−iθ/2}, e^{iθ/2}) V⁻¹` (`blochR_eq`). Then:
`R_φ(θ) ∈ SU(2)` as a product of unitaries with determinant `e^{−iθ/2}e^{iθ/2} = 1`; Eq. (8) by
`cos(φ/2) = √(1 − λ)`, `sin(φ/2) = √λ`; Eq. (9) since `V = I` at `φ = 0`.
-/

namespace QCertBench.PHASEREFL

open QCertBench.CIRCUIT Matrix
open scoped ComplexConjugate

noncomputable section

/-- The real rotation `[[cos x, −sin x], [sin x, cos x]]`. -/
def rotV (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos x : ℂ), -(Real.sin x : ℂ); (Real.sin x : ℂ), (Real.cos x : ℂ)]

/-- Its inverse and transpose `[[cos x, sin x], [−sin x, cos x]]`. -/
def rotW (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos x : ℂ), (Real.sin x : ℂ); -(Real.sin x : ℂ), (Real.cos x : ℂ)]

/-- `diag(e^{−iθ/2}, e^{iθ/2})`. -/
def diagR (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![expI (-(θ / 2)), expI (θ / 2)]

lemma diagonal_two (u v : ℂ) : diagonal ![u, v] = !![u, 0; 0, v] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma cos_sq_add_sin_sq_C (x : ℝ) : (Real.cos x : ℂ) ^ 2 + (Real.sin x : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq x

/-- Two `2 × 2` matrices in `!![…]` form are equal when their entries are. -/
lemma of_two_eq {a b c d a' b' c' d' : ℂ} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') : !![a, b; c, d] = !![a', b'; c', d'] := by
  rw [ha, hb, hc, hd]

lemma rotV_mul_rotW (x : ℝ) : rotV x * rotW x = 1 := by
  have h := cos_sq_add_sin_sq_C x
  rw [rotV, rotW, mul_fin_two, one_fin_two]
  exact of_two_eq (by linear_combination h) (by ring) (by ring) (by linear_combination h)

lemma rotW_mul_rotV (x : ℝ) : rotW x * rotV x = 1 := by
  have h := cos_sq_add_sin_sq_C x
  rw [rotV, rotW, mul_fin_two, one_fin_two]
  exact of_two_eq (by linear_combination h) (by ring) (by ring) (by linear_combination h)

lemma rotV_inv (x : ℝ) : (rotV x)⁻¹ = rotW x :=
  Matrix.inv_eq_right_inv (rotV_mul_rotW x)

lemma rotV_isUnit (x : ℝ) : IsUnit (rotV x) :=
  ⟨⟨rotV x, rotW x, rotV_mul_rotW x, rotW_mul_rotV x⟩, rfl⟩

/-- `V diag(u, v) Vᵀ` written out. -/
lemma rotV_diag_rotW (x : ℝ) (u v : ℂ) :
    rotV x * diagonal ![u, v] * rotW x =
      !![(Real.cos x : ℂ) * Real.cos x * u + Real.sin x * Real.sin x * v,
          Real.cos x * Real.sin x * (u - v);
        Real.cos x * Real.sin x * (u - v),
          Real.sin x * Real.sin x * u + Real.cos x * Real.cos x * v] := by
  rw [diagonal_two, rotV, rotW, mul_fin_two, mul_fin_two]
  exact of_two_eq (by ring) (by ring) (by ring) (by ring)

/-- The exponent of `R_φ(θ)`, diagonalized by the rotation by `φ/2`. -/
lemma exponent_eq (φ θ : ℝ) :
    -(Complex.I * ((θ / 2 : ℝ) : ℂ)) •
        ((Real.cos φ : ℂ) • PAULI.pauliZMat + (Real.sin φ : ℂ) • pauliXMat) =
      rotV (φ / 2) * diagonal ![-(Complex.I * ((θ / 2 : ℝ) : ℂ)), Complex.I * ((θ / 2 : ℝ) : ℂ)] *
        (rotV (φ / 2))⁻¹ := by
  have hc : Real.cos φ = Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 := by
    rw [← Real.cos_two_mul', mul_div_cancel₀ φ two_ne_zero]
  have hs : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ φ two_ne_zero]
  have hc' : (Real.cos φ : ℂ) = (Real.cos (φ / 2) : ℂ) ^ 2 - (Real.sin (φ / 2) : ℂ) ^ 2 := by
    rw [hc]; push_cast; ring
  have hs' : (Real.sin φ : ℂ) = 2 * (Real.sin (φ / 2) : ℂ) * (Real.cos (φ / 2) : ℂ) := by
    rw [hs]; push_cast; ring
  rw [rotV_inv, rotV_diag_rotW, hc', hs', PAULI.pauliZMat, pauliXMat, smul_of, smul_of,
    of_add_of, smul_of]
  simp only [smul_cons, smul_eq_mul, smul_empty, cons_add_cons, empty_add_empty]
  exact of_two_eq (by ring) (by ring) (by ring) (by ring)

/-- `R_φ(θ) = V diag(e^{−iθ/2}, e^{iθ/2}) V⁻¹`, with `V` the rotation by `φ/2`. -/
theorem blochR_eq (φ θ : ℝ) : blochR φ θ = rotV (φ / 2) * diagR θ * rotW (φ / 2) := by
  rw [blochR, exponent_eq, Matrix.exp_conj _ _ (rotV_isUnit _), Matrix.exp_diagonal, Pi.exp_def,
    rotV_inv, diagR]
  congr 3
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, cons_val_zero]
    rw [← Complex.exp_eq_exp_ℂ, expI]
    congr 1
    push_cast
    ring
  · simp only [Fin.mk_one, cons_val_one, cons_val_zero]
    rw [← Complex.exp_eq_exp_ℂ, expI]
    congr 1
    push_cast
    ring

/-! ## `SU(2)` -/

lemma star_rotV (x : ℝ) : star (rotV x) = rotW x := by
  rw [rotV, rotW, star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal]

lemma star_rotW (x : ℝ) : star (rotW x) = rotV x := by
  rw [rotV, rotW, star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal]

lemma rotV_mem (x : ℝ) : rotV x ∈ unitaryGroup (Fin 2) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (by rw [star_rotV, rotV_mul_rotW])

lemma rotW_mem (x : ℝ) : rotW x ∈ unitaryGroup (Fin 2) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (by rw [star_rotW, rotW_mul_rotV])

lemma diagR_mem (θ : ℝ) : diagR θ ∈ unitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_unitaryGroup_iff.mpr ?_
  rw [diagR, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, cons_val_zero, Pi.star_apply, RCLike.star_def, conj_expI, neg_neg]
    rw [mul_comm, expI_mul_expI_neg]
  · simp only [Fin.mk_one, cons_val_one, cons_val_zero, Pi.star_apply, RCLike.star_def, conj_expI]
    rw [expI_mul_expI_neg]

lemma det_rotV (x : ℝ) : (rotV x).det = 1 := by
  rw [rotV, det_fin_two_of]
  linear_combination cos_sq_add_sin_sq_C x

lemma det_rotW (x : ℝ) : (rotW x).det = 1 := by
  rw [rotW, det_fin_two_of]
  linear_combination cos_sq_add_sin_sq_C x

lemma det_diagR (θ : ℝ) : (diagR θ).det = 1 := by
  rw [diagR, det_diagonal, Fin.prod_univ_two]
  simp only [Fin.isValue, cons_val_zero, cons_val_one]
  rw [mul_comm, expI_mul_expI_neg]

/-- YLC: "SU(2) representations": `R_φ(θ) ∈ SU(2)`. -/
theorem su2_proof : SU2 := by
  intro φ θ
  rw [blochR_eq]
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
  · exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (rotV_mem _) (diagR_mem _)) (rotW_mem _)
  · rw [det_mul, det_mul, det_rotV, det_diagR, det_rotW]
    norm_num

/-! ## Eqs. (8) and (9) -/

/-- **YLC Eq. (8)**. -/
theorem eq8_proof : Eq8 := by
  intro lam h0 h1 φs hφ0 hφπ hsin α
  have hcos : Real.cos (φs / 2) = Real.sqrt (1 - lam) := by
    have hnn : 0 ≤ Real.cos (φs / 2) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
    conv_lhs => rw [← Real.sqrt_sq hnn]
    rw [Real.cos_sq', hsin, Real.sq_sqrt h0.le]
  rw [blochR_eq, diagR, rotV_diag_rotW, hcos, hsin, matSs, smul_of]
  simp only [smul_cons, smul_eq_mul, smul_empty]
  set C : ℂ := (Real.sqrt (1 - lam) : ℂ) with hC
  set S : ℂ := (Real.sqrt lam : ℂ) with hS
  set U : ℂ := expI (-(α / 2)) with hU
  set V : ℂ := expI (α / 2) with hV
  set Ex : ℂ := expI (-α) with hEx
  have hcc : C * C = 1 - (lam : ℂ) := by
    rw [hC, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    push_cast
    ring
  have hss : S * S = (lam : ℂ) := by
    rw [hS, ← Complex.ofReal_mul, Real.mul_self_sqrt h0.le]
  have hcs : (Real.sqrt (lam * (1 - lam)) : ℂ) = S * C := by
    rw [hS, hC, Real.sqrt_mul h0.le]
    push_cast
    ring
  have huu : U * U = Ex := by
    rw [hU, hEx, ← expI_add]
    congr 1
    ring
  have huv : U * V = 1 := by
    rw [hU, hV, mul_comm, expI_mul_expI_neg]
  have h1' : ((1 - lam : ℝ) : ℂ) = 1 - (lam : ℂ) := by push_cast; ring
  rw [h1', hcs]
  exact of_two_eq
    (by linear_combination (-Ex) * hcc - hss - (C * C) * huu - (S * S) * huv)
    (by linear_combination (-(C * S)) * huu + (C * S) * huv)
    (by linear_combination (-(C * S)) * huu + (C * S) * huv)
    (by linear_combination (-Ex) * hss - hcc - (S * S) * huu - (C * C) * huv)

/-- **YLC Eq. (9)**. -/
theorem eq9_proof : Eq9 := by
  intro β
  rw [blochR_eq, diagR, rotV_diag_rotW, zero_div, Real.cos_zero, Real.sin_zero, matSt, smul_of]
  simp only [smul_cons, smul_eq_mul, smul_empty, Complex.ofReal_one, Complex.ofReal_zero]
  have h1 : expI (β / 2) * expI (-(β / 2)) = 1 := expI_mul_expI_neg _
  have h2 : expI (β / 2) * expI (β / 2) = expI β := by
    rw [← expI_add]
    congr 1
    ring
  exact of_two_eq (by linear_combination -h1) (by ring) (by ring) (by linear_combination -h2)

end

end QCertBench.PHASEREFL
