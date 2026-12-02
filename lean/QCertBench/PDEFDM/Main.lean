import QCertBench.PDEFDM.Lambda1
import QCertBench.PDEFDM.Kron

/-!
# PDEFDM: the main theorem

`statement : Statement`: the facts about CLO20's difference operators `L` and `L′` that the proofs of
Lemmas 2–3 establish. `lap_singular` records why the printed `κ(L)` is not meaningful (PDEFDM-1): `L` has
determinant `0`, so Mathlib's inverse is `0`; it is not part of `Statement`.
-/

namespace QCertBench.PDEFDM

open Matrix

/-- **The statement of item PDEFDM.** -/
theorem statement : Statement :=
  ⟨eq38, eq323, normBound, zeroRowSums, eigenpairs, lambda1, kronNorm, kronEigen⟩

/-- PDEFDM-1: `L` is singular (`L𝟙 = 0`), so `det L = 0` and Mathlib's `L⁻¹` is `0`. -/
theorem lap_singular {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : (lap n k).det = 0 ∧ (lap n k)⁻¹ = 0 := by
  have hdet : (lap n k).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ => 1, fun h => ?_, zeroRowSums n k hn⟩
    have := congrFun h ⟨0, by omega⟩
    simp at this
  refine ⟨hdet, Matrix.nonsing_inv_apply_not_isUnit _ ?_⟩
  rw [isUnit_iff_ne_zero, hdet]
  simp

end QCertBench.PDEFDM
