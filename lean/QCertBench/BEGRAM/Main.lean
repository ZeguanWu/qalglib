import QCertBench.BEGRAM.Statement
import QCertBench.BLOCKENC.Basic
import QCertBench.CIRCUIT.Basic

/-!
# BEGRAM: the derivation of GSLW Lemma 47

GSLW print no proof of Lemma 47 (issue BEGRAM-1), so this is the agent's derivation, not the source's
route, and `lemma47` is not counted as a complete source theorem. The block of `U_L†U_R` has entry
`(i, j)` equal to `⟨ψ_i|φ_j⟩`; the rest is Definition 43.
-/

namespace QCertBench.BEGRAM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped Matrix.Norms.L2Operator

variable {a s : ℕ}

/-- The prepared vector is a column of the unitary: `ψ_i(z) = U_L(z, 0^a i)`. -/
lemma Prepares.apply {U : Op (a + s)} {ψ : Qubits s → State (a + s)} (h : Prepares U ψ)
    (i : Qubits s) (z : Qubits (a + s)) : ψ i z = U z (Fin.append 0 i) := by
  rw [← h i, tensor_ket, act_ket]

/-- **The block is the Gram matrix**: `(⟨0|^{⊗a} ⊗ I)U_L†U_R(|0⟩^{⊗a} ⊗ I) = A`, with no error. -/
theorem block_eq_gram {UL UR : Op (a + s)} {ψ φ : Qubits s → State (a + s)}
    (hL : Prepares UL ψ) (hR : Prepares UR φ) : block (ULᴴ * UR) = gram ψ φ := by
  ext i j
  rw [block_apply, gram, of_apply, PiLp.inner_apply, mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [conjTranspose_apply, hL.apply, hR.apply, RCLike.inner_apply, mul_comm]
  rfl

/-- **GSLW Lemma 47, the printed claim**, by the agent's derivation (issue BEGRAM-1). -/
theorem lemma47 : Lemma47 := by
  intro s a UL UR ψ φ hUL hUR hL hR
  refine ⟨mul_mem (Unitary.star_mem hUL) hUR, one_pos, le_rfl, ?_⟩
  rw [block_eq_gram hL hR]
  simp

end QCertBench.BEGRAM
