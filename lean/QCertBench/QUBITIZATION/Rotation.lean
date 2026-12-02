import QCertBench.QUBITIZATION.Statement

/-!
# QUBITIZATION: LC16 Eqs. (5)–(7)

`θ_λ = cos⁻¹ λ` (Mathlib's `Real.arccos`) has `cos θ_λ = λ` and `sin θ_λ = √(1 − λ²)`
(`Real.cos_arccos`, `Real.sin_arccos`). `e^{−iŶθ}` is computed by diagonalizing:
`−iθŶ = P diag(−iθ, iθ) P⁻¹` with `P = [[1, 1], [i, −i]]`, so
`e^{−iŶθ} = P diag(e^{−iθ}, e^{iθ}) P⁻¹ = [[cos θ, −sin θ], [sin θ, cos θ]]`
(Mathlib's `Matrix.exp_conj` and `Matrix.exp_diagonal`).
-/

namespace QCertBench.QUBITIZATION

open Matrix Complex

lemma diagonal_fin_two' (x y : ℂ) : diagonal ![x, y] = !![x, 0; 0, y] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- `e^{−iŶθ} = [[cos θ, −sin θ], [sin θ, cos θ]]`. -/
lemma exp_pauliY (θ : ℝ) :
    NormedSpace.exp ((-(θ : ℂ) * I) • pauliYMat) =
      !![(Real.cos θ : ℂ), -(Real.sin θ : ℂ); (Real.sin θ : ℂ), (Real.cos θ : ℂ)] := by
  set P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; I, -I] with hP
  set Q : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, -I / 2; 1 / 2, I / 2] with hQ
  have hPQ : P * Q = 1 := by
    rw [hP, hQ, Matrix.mul_fin_two, Matrix.one_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hQP : Q * P = 1 := by
    rw [hP, hQ, Matrix.mul_fin_two, Matrix.one_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hu : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  have hinv : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  have hA : (-(θ : ℂ) * I) • pauliYMat = P * diagonal ![-(θ : ℂ) * I, (θ : ℂ) * I] * P⁻¹ := by
    rw [hinv, hP, hQ, diagonal_fin_two', Matrix.mul_fin_two, Matrix.mul_fin_two, pauliYMat,
      Matrix.smul_of]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [hA, Matrix.exp_conj _ _ hu, Matrix.exp_diagonal, Pi.exp_def, hinv]
  have e1 : NormedSpace.exp (-(θ : ℂ) * I) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
    rw [← Complex.exp_eq_exp_ℂ, show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have e2 : NormedSpace.exp ((θ : ℂ) * I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
    rw [← Complex.exp_eq_exp_ℂ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hd : (fun i => NormedSpace.exp (![-(θ : ℂ) * I, (θ : ℂ) * I] i)) =
      ![(Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I, (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I] := by
    ext i; fin_cases i
    · exact e1
    · exact e2
  rw [hd, hP, hQ, diagonal_fin_two', Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **LC16 Eqs. (5)–(7).** -/
theorem rotation_proof : Rotation := by
  intro l h1 h2
  have hc := Real.cos_arccos h1 h2
  have hs := Real.sin_arccos l
  have hsq : Real.sqrt (1 - l ^ 2) ^ 2 = 1 - l ^ 2 := Real.sq_sqrt (by nlinarith)
  refine ⟨hc, hs, ?_, ?_⟩
  · rw [exp_pauliY, hc, hs, rotBlock]
  · rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    have hsqC : ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) =
        1 - (l : ℂ) * l := by
      rw [← Complex.ofReal_mul, ← pow_two, hsq]; push_cast; ring
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotBlock, Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination hsqC | ring1
    · rw [rotBlock, Matrix.det_fin_two_of]
      linear_combination hsqC

end QCertBench.QUBITIZATION
