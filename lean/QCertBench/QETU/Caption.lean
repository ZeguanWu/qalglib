import QCertBench.QETU.Theorem1

/-!
# QETU: the caption of Fig. 7

`V† = (X ⊗ I) V (X ⊗ I)` for Hermitian `H` (conjugation by `X` on the ancilla swaps the two blocks,
and `(e^{±iH})† = e^{∓iH}`); `e^{iφX}X = −ie^{i(φ+π/2)X}`, so the printed `+i` is false (`φ = 0`).
-/

namespace QCertBench.QETU

open Matrix Complex QCertBench.QSPSYM QCertBench.CIRCUIT Polynomial
open scoped Kronecker

noncomputable section

variable {n : ℕ}

lemma proj0_eq : proj (![0] : Qubits 1) = op1 !![1, 0; 0, 0] := by
  have h := proj_comb 1 0
  simpa using h

lemma proj1_eq : proj (![1] : Qubits 1) = op1 !![0, 0; 0, 1] := by
  have h := proj_comb 0 1
  simpa using h

lemma X_proj0_X : op1 pauliXMat * proj (![0] : Qubits 1) * op1 pauliXMat = proj ![1] := by
  rw [proj0_eq, proj1_eq, ← op1_mul, ← op1_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma X_proj1_X : op1 pauliXMat * proj (![1] : Qubits 1) * op1 pauliXMat = proj ![0] := by
  rw [proj0_eq, proj1_eq, ← op1_mul, ← op1_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma conjX_twoBlock (A B : Op n) :
    embed (anc n) (op1 pauliXMat) * twoBlock A B * embed (anc n) (op1 pauliXMat) = twoBlock B A := by
  rw [anc, embed_castAddEmb, twoBlock, twoBlock, reindex_mul_reindex, reindex_mul_reindex]
  congr 1
  rw [mul_add, add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul]
  simp only [one_mul, mul_one]
  rw [X_proj0_X, X_proj1_X, add_comm]

theorem fig7Caption : Fig7Caption := by
  refine ⟨fun n H hH => ?_, fun φ => ?_, ?_⟩
  · rw [vOracle_eq_twoBlock, twoBlock_conjTranspose, conjX_twoBlock]
    congr 1
    · rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hH.eq, Complex.star_def, Complex.conj_I,
        neg_smul]
    · rw [← Matrix.exp_conjTranspose, conjTranspose_neg, conjTranspose_smul, hH.eq, Complex.star_def,
        Complex.conj_I, neg_smul, neg_neg]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [xRot, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add_pi_div_two,
        Real.sin_add_pi_div_two, ← mul_assoc]
  · intro h
    have h1 := congrFun (congrFun (h 0) 0) 1
    simp [xRot, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two, ← mul_assoc] at h1
    norm_num at h1

end

end QCertBench.QETU
