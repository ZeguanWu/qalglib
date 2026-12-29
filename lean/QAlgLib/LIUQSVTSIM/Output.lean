import QAlgLib.CTMODEL.Main

/-!
# LIUQSVTSIM: from the block to the full output

Liu et al. (arXiv:2610.18589v1) p. 4: a unitary whose block is within `δ'` of a unitary `V` has
full-output error at most `√(2δ')`. With `K` the isometry that adds the ancillas, `X = K†MK` the block
and `D = MK − KV`: `D†D = (V − X)†V + V†(V − X)`, so `‖D‖² ≤ 2‖V − X‖`.
-/

namespace QAlgLib.LIUQSVTSIM

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem norm_le_one_of_mul_self {V : Matrix κ κ ℂ} (hV : Vᴴ * V = 1) : ‖V‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self V
  rw [hV] at h
  have h1 : ‖(1 : Matrix κ κ ℂ)‖ ≤ 1 := by
    have := l2_opNorm_conjTranspose_mul_self (1 : Matrix κ κ ℂ)
    rw [conjTranspose_one, Matrix.one_mul] at this
    nlinarith [norm_nonneg (1 : Matrix κ κ ℂ), sq_nonneg (‖(1 : Matrix κ κ ℂ)‖ - 1)]
  nlinarith [norm_nonneg V]

/-- **The full-output error from the block-encoding error.** -/
theorem norm_output_le {K : Matrix ι κ ℂ} {M : Matrix ι ι ℂ} {V : Matrix κ κ ℂ} (hK : Kᴴ * K = 1)
    (hM : Mᴴ * M = 1) (hV : Vᴴ * V = 1) {δ : ℝ} (h : ‖V - Kᴴ * M * K‖ ≤ δ) :
    ‖M * K - K * V‖ ≤ √(2 * δ) := by
  obtain ⟨X, hX⟩ : ∃ X, X = Kᴴ * M * K := ⟨_, rfl⟩
  rw [← hX] at h
  have hXc : Xᴴ = Kᴴ * Mᴴ * K := by
    rw [hX, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have e : (M * K - K * V)ᴴ * (M * K - K * V) = (V - X)ᴴ * V + Vᴴ * (V - X) := by
    have e1 : (M * K)ᴴ * (M * K) = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hM, Matrix.one_mul, hK]
    have e2 : (M * K)ᴴ * (K * V) = Xᴴ * V := by
      rw [hXc, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    have e3 : (K * V)ᴴ * (M * K) = Vᴴ * X := by
      rw [hX, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    have e4 : (K * V)ᴴ * (K * V) = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ, hK, Matrix.one_mul, hV]
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, e1, e2, e3, e4,
      conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hV]
    abel
  have hVn := norm_le_one_of_mul_self hV
  have hVn' : ‖Vᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have h1 : ‖(V - X)ᴴ * V‖ ≤ δ := by
    refine (l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact (mul_le_of_le_one_right (norm_nonneg _) hVn).trans h
  have h2 : ‖Vᴴ * (V - X)‖ ≤ δ :=
    (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hVn').trans h)
  refine Real.le_sqrt_of_sq_le ?_
  have h3 := l2_opNorm_conjTranspose_mul_self (M * K - K * V)
  rw [e] at h3
  rw [sq, ← h3]
  linarith [norm_add_le ((V - X)ᴴ * V) (Vᴴ * (V - X))]

end

end QAlgLib.LIUQSVTSIM
