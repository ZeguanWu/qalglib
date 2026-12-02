import QCertBench.DFT.Basic
import QCertBench.CIRCUIT.Model

/-!
# DFT: `F_N` as a vector transform and as a quantum operation

de Wolf §4.1 (`F₂ = H`, `v̂ = F_N v`) and §4.4 (arXiv:1907.09415v6); Dervovic et al. Eqs. (6)–(7)
(arXiv:1802.08227v1): the action on basis states of `F_N` and `F_N^†`, and norm preservation,
which follows from unitarity because `Matrix.toEuclideanCLM` is a star-algebra isomorphism.
-/

namespace QCertBench.DFT

open Matrix

noncomputable section

lemma root_two : root 2 = -1 := by
  rw [root]
  push_cast
  rw [show 2 * (Real.pi : ℂ) * Complex.I / 2 = Real.pi * Complex.I by ring]
  exact Complex.exp_pi_mul_I

/-- de Wolf §4.1: `F₂ = H`. -/
lemma dft_two : dft 2 = CIRCUIT.hadamardMat := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [dft_apply, root_two, CIRCUIT.hadamardMat, scale]

/-- de Wolf §4.1: `v̂_j = (1/√N) ∑_k ω_N^{jk} v_k`. -/
lemma dft_mulVec_apply (N : ℕ) (v : Fin N → ℂ) (j : Fin N) :
    (dft N *ᵥ v) j = scale N * ∑ k : Fin N, root N ^ ((j : ℕ) * (k : ℕ)) * v k := by
  simp only [mulVec, dotProduct, dft_apply, Finset.mul_sum, mul_assoc]

/-- A matrix maps the basis state `|j⟩` to its column `j`, `∑_k A_{kj} |k⟩`. -/
lemma toEuclideanCLM_single {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (j : Fin N) :
    toEuclideanCLM (𝕜 := ℂ) A (EuclideanSpace.single j 1) =
      ∑ k : Fin N, A k j • EuclideanSpace.single k (1 : ℂ) := by
  ext i
  simp [EuclideanSpace.single, mulVec, dotProduct, Pi.single_apply]

/-- Dervovic et al. (6): `F_N |j⟩ = (1/√N) ∑_k ω_N^{jk} |k⟩`. -/
lemma dft_single (N : ℕ) (j : Fin N) :
    toEuclideanCLM (𝕜 := ℂ) (dft N) (EuclideanSpace.single j 1) =
      ∑ k : Fin N, (scale N * root N ^ ((j : ℕ) * (k : ℕ))) • EuclideanSpace.single k (1 : ℂ) := by
  rw [toEuclideanCLM_single]
  simp only [dft_apply, mul_comm (_ : ℕ) (j : ℕ)]

/-- Dervovic et al. (7): `F_N^† |k⟩ = (1/√N) ∑_x ω_N^{-kx} |x⟩`. -/
lemma conjTranspose_dft_single (N : ℕ) (k : Fin N) :
    toEuclideanCLM (𝕜 := ℂ) (dft N)ᴴ (EuclideanSpace.single k 1) =
      ∑ x : Fin N, (scale N * root N ^ (-(((k : ℕ) : ℤ) * ((x : ℕ) : ℤ)))) •
        EuclideanSpace.single x (1 : ℂ) := by
  rw [toEuclideanCLM_single]
  simp only [conjTranspose_dft_apply, mul_comm (((_ : Fin N) : ℕ) : ℤ) ((k : ℕ) : ℤ)]

/-- de Wolf §4.4: as a quantum operation `F_N` preserves norms. -/
lemma norm_dft_apply_vec (N : ℕ) (v : EuclideanSpace ℂ (Fin N)) :
    ‖toEuclideanCLM (𝕜 := ℂ) (dft N) v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary
    (Unitary.map_mem (toEuclideanCLM (𝕜 := ℂ) (n := Fin N)) (dft_mem_unitaryGroup N)) v

end

end QCertBench.DFT
