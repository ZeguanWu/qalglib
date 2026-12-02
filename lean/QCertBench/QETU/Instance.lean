import QCertBench.QETU.Theorem1

/-!
# QETU: the printed step (B11) fails

`Φ = (π/4, π/2, π/4)` gives (B4) with `F = 1 − 2x²`, `G = 0`, `Q = −2x` (`uzProd_phiEx_eq`: with
`e = e^{i arccos x} = x + i√(1−x²)`, the product is `[[I²r²(e² + ē²), …], [Ir²(e² + I²ē²), …]]`,
`r = √2/2`). For `n = 0`, `H = −π/2` (`λ = −π/2`, `x = cos(−π/4) = √2/2`), `qetu_eigen` gives
`𝒰|0⟩ = F(x)|0⟩ + (Q(x) sin(−π/4))|1⟩ = |1⟩`, while `U_{Φ_z}(x)|0⟩ = F(x)|0⟩ + Q(x)√(1−x²)|1⟩ = −|1⟩`.
-/

namespace QCertBench.QETU

open Matrix Complex QCertBench.QSPSYM QCertBench.QSPCHAR QCertBench.CIRCUIT Polynomial Set

noncomputable section

lemma phiEx_isSymmetric : IsSymmetric phiEx := by
  intro j
  fin_cases j <;> rfl

lemma uzProd_phiEx (x : ℝ) :
    uzProd phiEx x = xRot (Real.pi / 4) * (WzConj x * xRot (Real.pi / 2) * (Wz x * xRot (Real.pi / 4))) := by
  simp only [uzProd, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rfl

lemma xRot_pi4 : xRot (Real.pi / 4) =
    !![((Real.sqrt 2 : ℝ) : ℂ) / 2, I * (((Real.sqrt 2 : ℝ) : ℂ) / 2);
      I * (((Real.sqrt 2 : ℝ) : ℂ) / 2), ((Real.sqrt 2 : ℝ) : ℂ) / 2] := by
  rw [xRot, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  rfl

lemma xRot_pi2 : xRot (Real.pi / 2) = !![0, I; I, 0] := by
  rw [xRot, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- `Φ = (π/4, π/2, π/4)` gives (B4) with `F = 1 − 2x²`, `G = 0`, `Q = −2x`. -/
theorem uzProd_phiEx_eq {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : uzProd phiEx x = zMat fEx gEx qEx x := by
  have hs0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have he : cexp ((Real.arccos x : ℂ) * I) = (x : ℂ) + I * ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) := by
    rw [exp_real_mul_I, Real.cos_arccos hx.1 hx.2, Real.sin_arccos]
    ring
  have he' : cexp (-((Real.arccos x : ℂ) * I)) = (x : ℂ) - I * ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) := by
    rw [← neg_mul, ← ofReal_neg, exp_real_mul_I, Real.cos_neg, Real.sin_neg,
      Real.cos_arccos hx.1 hx.2, Real.sin_arccos]
    push_cast
    ring
  have hs : ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt hs0]
    push_cast
    ring
  have hr : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hI : I ^ 2 = -1 := I_sq
  rw [uzProd_phiEx, WzConj_eq, xRot_pi4, xRot_pi2, Wz, he, he']
  simp only [zMat, fEx, gEx, qEx, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, eval_neg,
    eval_zero]
  push_cast
  set r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  set s : ℂ := ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)
  set y : ℂ := (x : ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val',
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · linear_combination ((1 - y ^ 2) * I ^ 2 + 2 * y ^ 2 - 1) * hI +
      (I ^ 2 * (2 * y ^ 2 + 2 * I ^ 2 * s ^ 2)) / 4 * hr + I ^ 4 * hs
  · linear_combination ((1 / 2) * (I * y ^ 2 + I ^ 3 * s ^ 2) - y * s * (2 - I ^ 2)) * hI +
      (I * ((y - I * s) ^ 2 + I ^ 2 * (y + I * s) ^ 2)) / 4 * hr
  · linear_combination ((1 / 2) * (I * y ^ 2 + I ^ 3 * s ^ 2) + y * s * (2 - I ^ 2)) * hI +
      (I * ((y + I * s) ^ 2 + I ^ 2 * (y - I * s) ^ 2)) / 4 * hr
  · linear_combination ((1 - y ^ 2) * I ^ 2 + 2 * y ^ 2 - 1) * hI +
      (I ^ 2 * (2 * y ^ 2 + 2 * I ^ 2 * s ^ 2)) / 4 * hr + I ^ 4 * hs

lemma hEx_isHermitian : hEx.IsHermitian := by
  show (((-(Real.pi / 2) : ℝ) : ℂ) • (1 : Op 0))ᴴ = _
  rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  rfl

lemma act_hEx : act hEx (ket (0 : Qubits 0)) = ((-(Real.pi / 2) : ℝ) : ℂ) • ket (0 : Qubits 0) := by
  rw [hEx, act_smul, act_one]
  rfl

theorem proofStepB11 : ProofStepB11 := by
  have hB4 : ∀ x ∈ Icc (-1 : ℝ) 1, uzProd phiEx x = zMat fEx gEx qEx x := fun x hx =>
    uzProd_phiEx_eq hx
  refine ⟨phiEx_isSymmetric, hB4, hEx_isHermitian, act_hEx, ?_⟩
  set t : ℝ := Real.sqrt 2 / 2 with ht
  have ht2 : t ^ 2 = 1 / 2 := by
    rw [ht, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have ht0 : 0 ≤ t := by positivity
  have hc : Real.cos (-(Real.pi / 2) / 2) = t := by
    rw [show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.cos_pi_div_four]
  have hsn : Real.sin (-(Real.pi / 2) / 2) = -t := by
    rw [show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.sin_neg, Real.sin_pi_div_four]
  have hsq : Real.sqrt (1 - t ^ 2) = t := by
    rw [show 1 - t ^ 2 = t ^ 2 by rw [ht2]; norm_num, Real.sqrt_sq ht0]
  have hF : fEx.eval t = 0 := by
    simp only [fEx, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
    rw [ht2]
    norm_num
  have hG : gEx.eval t = 0 := by simp [gEx]
  have hα : qEx.eval t * Real.sin (-(Real.pi / 2) / 2) = 1 := by
    simp only [qEx, eval_neg, eval_mul, eval_C, eval_X]
    rw [hsn]
    nlinarith [ht2]
  have hU : qEx.eval t * Real.sqrt (1 - t ^ 2) = -1 := by
    simp only [qEx, eval_neg, eval_mul, eval_C, eval_X]
    rw [hsq]
    nlinarith [ht2]
  rw [qetu_eigen (d := 2) ⟨1, rfl⟩ phiEx fEx gEx qEx hB4 hEx_isHermitian act_hEx, tensor_col0,
    hB4 _ (cos_mem_Icc _)]
  simp only [zMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [hc, hF, hG, hα, ← ofReal_mul, hU]
  intro h
  have h1 := congrArg (fun φ : State (1 + 0) => φ (Fin.append (![1] : Qubits 1) (0 : Qubits 0))) h
  simp only [LCU2.qubit1_zero, LCU2.qubit1_one] at h1
  simp [LCUEXACT.tensor_append, ket_apply] at h1
  norm_num at h1

end

end QCertBench.QETU
