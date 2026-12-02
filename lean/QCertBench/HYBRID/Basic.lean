import QCertBench.HYBRID.Statement

/-!
# HYBRID: unitaries and their products have norm at most `1`

The facts LL uses in Eq. (1.68), "since all `Uᵢ, Ũᵢ` are unitary matrices": a unitary has
operator norm at most `1` (block `opnorm`: `‖U‖ = 1`, or `0` on the zero space), and so does an
ordered product of unitaries.
-/

namespace QCertBench.HYBRID

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem norm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_const_le (1 : ℂ)).trans (by simp)

/-- A unitary matrix has operator norm at most `1`: `‖U‖² = ‖U†U‖ = ‖I‖ ≤ 1`. -/
theorem norm_le_one_of_mem_unitaryGroup {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    ‖U‖ ≤ 1 := by
  have h : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose,
      (mem_unitaryGroup_iff').1 hU]
    exact norm_one_le
  nlinarith [norm_nonneg U]

/-- The product `U K ⋯ U 1` of unitaries is unitary. -/
theorem orderedProd_mem_unitaryGroup (U : ℕ → Matrix n n ℂ) :
    ∀ K : ℕ, (∀ i ∈ Finset.Icc 1 K, U i ∈ unitaryGroup n ℂ) →
      orderedProd U K ∈ unitaryGroup n ℂ
  | 0, _ => one_mem _
  | k + 1, h =>
    mul_mem (h (k + 1) (by simp))
      (orderedProd_mem_unitaryGroup U k fun i hi =>
        h i (Finset.Icc_subset_Icc_right (Nat.le_succ k) hi))

theorem norm_orderedProd_le_one (U : ℕ → Matrix n n ℂ) (K : ℕ)
    (h : ∀ i ∈ Finset.Icc 1 K, U i ∈ unitaryGroup n ℂ) : ‖orderedProd U K‖ ≤ 1 :=
  norm_le_one_of_mem_unitaryGroup (orderedProd_mem_unitaryGroup U K h)

end QCertBench.HYBRID
