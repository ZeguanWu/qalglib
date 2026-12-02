import QCertBench.CASQLSP.Symm

/-!
# CASQLSP: the state after `T` walk steps (CAS22 §IV.C "two further subtleties", App. G)

`WalkData R Z U`: `R`, `Z`, every `U j` are Hermitian involutions, `RZ = ZR` and `ZU_jZ = −U_j`. The walk
is `W_j = R U_j`, the split is `σ_P = {i}`.

`final_state`: if `ψ` satisfies `W₀²ψ = −ψ` and `Zψ = ψ` (and so `Jψ = ψ`), the hypotheses of CAS22
Theorem 3 hold and `T` is even, then `U_T(T)ψ` is within `√2 · bound3 · ‖ψ‖` of `2p`, where `p = Πy`
(`Π = (1 + R)/2`) for the ideal adiabatic state `y = U_T^A(T) P₊(0) ψ`, and `p` satisfies `Πp = p`,
`Zp = p`, `ΠU_Tp = 0`, `‖2p‖ = ‖ψ‖`.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.DISCADIAB
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Matrices acting on vectors -/

/-- A matrix acting on `ℂ^ι`. -/
def av (M : Matrix ι ι ℂ) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) M

lemma av_mul (M N : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : av (M * N) v = av M (av N v) := by
  simp only [av, map_mul]; rfl
lemma av_one (v : EuclideanSpace ℂ ι) : av (1 : Matrix ι ι ℂ) v = v := by
  simp only [av, map_one]; rfl
lemma av_add (M N : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : av (M + N) v = av M v + av N v := by
  simp only [av, map_add]; rfl
lemma av_sub (M N : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : av (M - N) v = av M v - av N v := by
  simp only [av, map_sub]; rfl
lemma av_neg (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : av (-M) v = -av M v := by
  simp only [av, map_neg]; rfl
lemma av_smul (c : ℂ) (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : av (c • M) v = c • av M v := by
  simp only [av, map_smul]; rfl
lemma norm_av_le (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : ‖av M v‖ ≤ ‖M‖ * ‖v‖ := by
  have h : ‖M‖ = ‖av M‖ := rfl
  rw [h]; exact (av M).le_opNorm v
lemma inner_av (M : Matrix ι ι ℂ) (v w : EuclideanSpace ℂ ι) :
    ⟪av M v, w⟫_ℂ = ⟪v, av Mᴴ w⟫_ℂ := by
  simp only [av]
  rw [← ContinuousLinearMap.adjoint_inner_right]
  congr 1
  rw [← star_eq_conjTranspose, map_star, ContinuousLinearMap.star_eq_adjoint]
lemma norm_av_unitary {M : Matrix ι ι ℂ} (hM : M ∈ unitary (Matrix ι ι ℂ)) (v : EuclideanSpace ℂ ι) :
    ‖av M v‖ = ‖v‖ := by
  have h : ⟪av M v, av M v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [inner_av, ← av_mul, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hM, av_one]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖av M v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

end

end QCertBench.CASQLSP
