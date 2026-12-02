import QCertBench.ADVGEN.Statement
import QCertBench.ADVPOS.Main

/-!
# ADVGEN: the pairing inequality, the progress function and item 1

Route lemmas for item `ADVGEN`:

* `norm_pairing_le`: `|∑_{x,y} Γ[x, y] ⟨r_x|s_y⟩| ≤ ‖Γ‖ ‖R‖_F ‖S‖_F`. This is what the source's proof takes
  from its Theorem 4 (`|⟨A, B⟩| ≤ ‖A‖ ‖B‖_tr`) and Theorem 5 (`‖XY^*‖_tr ≤ ‖X‖_F ‖Y‖_F`) together, proved
  here directly: in each coordinate `w` of the workspace, the columns of `R` and `S` are vectors on the
  inputs, and `Γ` acts on them with norm `‖Γ‖`; then Cauchy–Schwarz over `w`.
* `progress_eq`: `W^t` as a pairing of the vectors `δ_x|ψ_x^t⟩`.
* `progress_zero`: `HLS07` item 1. `topEigenvector`: the start of the proof.
-/

namespace QCertBench.ADVGEN

open Matrix Finset QCertBench.HELSTROM QCertBench.ADVPOS
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

noncomputable section

/-! ## The pairing -/

section Pairing

variable {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W]

/-- `∑_{x,y} Γ[x, y] ⟨r_x|s_y⟩`, the source's `⟨Γ, XY^*⟩` for the matrices with rows `r_x` and `s_y`, up to
conjugation. -/
def pairing (Γ : Matrix I I ℂ) (r s : I → EuclideanSpace ℂ W) : ℂ :=
  ∑ x, ∑ y, Γ x y * ⟪r x, s y⟫_ℂ

/-- The column of the matrix with rows `r_x`, at the workspace label `w`. -/
def col (r : I → EuclideanSpace ℂ W) (w : W) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 fun x => r x w

omit [DecidableEq I] in
lemma sum_norm_sq_col (r : I → EuclideanSpace ℂ W) :
    ∑ w, ‖col r w‖ ^ 2 = ∑ x, ‖r x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, col]
  exact Finset.sum_comm

omit [DecidableEq I] in
lemma pairing_eq_sum (Γ : Matrix I I ℂ) (r s : I → EuclideanSpace ℂ W) :
    pairing Γ r s = ∑ w, ⟪col r w, WithLp.toLp 2 (Γ *ᵥ WithLp.ofLp (col s w))⟫_ℂ := by
  simp only [pairing, PiLp.inner_apply, RCLike.inner_apply, col, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  calc ∑ x, ∑ y, ∑ w, Γ x y * (s y w * conj (r x w))
      = ∑ x, ∑ w, ∑ y, Γ x y * (s y w * conj (r x w)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ w, ∑ x, ∑ y, Γ x y * (s y w * conj (r x w)) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring

/-- **The content of `HLS07` Theorems 4 and 5 that the proof uses.** -/
theorem norm_pairing_le (Γ : Matrix I I ℂ) (r s : I → EuclideanSpace ℂ W) :
    ‖pairing Γ r s‖ ≤ ‖Γ‖ * (√(∑ x, ‖r x‖ ^ 2) * √(∑ x, ‖s x‖ ^ 2)) := by
  rw [pairing_eq_sum]
  calc ‖∑ w, ⟪col r w, WithLp.toLp 2 (Γ *ᵥ WithLp.ofLp (col s w))⟫_ℂ‖
      ≤ ∑ w, ‖⟪col r w, WithLp.toLp 2 (Γ *ᵥ WithLp.ofLp (col s w))⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ w, ‖Γ‖ * (‖col r w‖ * ‖col s w‖) := by
        refine Finset.sum_le_sum fun w _ => (norm_inner_le_norm _ _).trans ?_
        have h := Matrix.l2_opNorm_mulVec Γ (col s w)
        calc ‖col r w‖ * ‖WithLp.toLp 2 (Γ *ᵥ WithLp.ofLp (col s w))‖
            ≤ ‖col r w‖ * (‖Γ‖ * ‖col s w‖) :=
              mul_le_mul_of_nonneg_left h (norm_nonneg _)
          _ = ‖Γ‖ * (‖col r w‖ * ‖col s w‖) := by ring
    _ = ‖Γ‖ * ∑ w, ‖col r w‖ * ‖col s w‖ := by rw [Finset.mul_sum]
    _ ≤ ‖Γ‖ * (√(∑ x, ‖r x‖ ^ 2) * √(∑ x, ‖s x‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [← sum_norm_sq_col r, ← sum_norm_sq_col s]
        exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma norm_pairing_self_le (Γ : Matrix I I ℂ) (r : I → EuclideanSpace ℂ W) :
    ‖pairing Γ r r‖ ≤ ‖Γ‖ * ∑ x, ‖r x‖ ^ 2 := by
  have h := norm_pairing_le Γ r r
  rwa [Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => by positivity)] at h

end Pairing

/-! ## The progress function -/

section Progress

variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

/-- The vectors `δ_x|ψ_x^t⟩`. -/
def scaled (A : Algorithm W) (Q : I → Matrix W W ℂ) (δ : I → ℂ) (t : ℕ) (x : I) :
    EuclideanSpace ℂ W :=
  δ x • A.stateAfter (Q x) t

omit [DecidableEq I] in
lemma hsInner_reducedInput (A : Algorithm W) (Q : I → Matrix W W ℂ) (Γ : Matrix I I ℂ) (δ : I → ℂ)
    (t : ℕ) :
    hsInner Γ (reducedInput A Q δ t) = conj (pairing Γ (scaled A Q δ t) (scaled A Q δ t)) := by
  simp only [hsInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    reducedInput, Matrix.of_apply, pairing, scaled, map_sum, map_mul, inner_smul_left,
    inner_smul_right, inner_conj_symm, Complex.star_def, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

omit [DecidableEq I] in
/-- `W^t` is the real part of the pairing of the vectors `δ_x|ψ_x^t⟩` with themselves. -/
lemma progress_eq (A : Algorithm W) (Q : I → Matrix W W ℂ) (Γ : Matrix I I ℂ) (δ : I → ℂ) (t : ℕ) :
    progress A Q Γ δ t = (pairing Γ (scaled A Q δ t) (scaled A Q δ t)).re := by
  rw [progress, hsInner_reducedInput, Complex.conj_re]

/-- **`HLS07` §3, item 1**: `⟨ψ_x⁰|ψ_y⁰⟩ = 1`, so `ρ^{(0)} = δδ^*`, and `W⁰ = ‖Γ‖`. -/
theorem progress_zero (A : Algorithm W) (Q : I → Matrix W W ℂ) {Γ : Matrix I I ℂ} {δ : I → ℂ}
    (hδ : ∑ x, ‖δ x‖ ^ 2 = 1) (hΓ : Γ *ᵥ δ = (‖Γ‖ : ℂ) • δ) :
    progress A Q Γ δ 0 = ‖Γ‖ := by
  set φ : EuclideanSpace ℂ W := opAct (A.first : Matrix W W ℂ) (EuclideanSpace.single A.zero 1)
    with hφ
  have hφ1 : ⟪φ, φ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hφ, norm_opAct A.first.2]
    simp
  have hentry : ∀ x, ∑ y, Γ x y * δ y = (‖Γ‖ : ℂ) * δ x := by
    intro x
    simpa [Matrix.mulVec, dotProduct] using congrFun hΓ x
  have hp : pairing Γ (scaled A Q δ 0) (scaled A Q δ 0) = (‖Γ‖ : ℂ) := by
    simp only [pairing, scaled, A.stateAfter_zero, inner_smul_left, inner_smul_right, ← hφ, hφ1,
      mul_one]
    calc ∑ x, ∑ y, Γ x y * (δ y * conj (δ x))
        = ∑ x, conj (δ x) * ∑ y, Γ x y * δ y := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ = (‖Γ‖ : ℂ) * ((∑ x, ‖δ x‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hentry, ← Complex.conj_mul' (δ x)]
          ring
      _ = (‖Γ‖ : ℂ) := by rw [hδ]; simp
  rw [progress_eq, hp, Complex.ofReal_re]

end Progress

/-! ## The eigenvector -/

/-- **`HLS07` §3, p. 7**: a Hermitian matrix on a non-empty index set has a unit eigenvector for `‖Γ‖`, or
`-Γ` has. By Mathlib, the spectral radius of a self-adjoint element of a C*-algebra is its norm. -/
theorem topEigenvector {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {Γ : Matrix I I ℂ}
    (hΓ : Γ.IsHermitian) :
    ∃ δ : I → ℂ, ∑ x, ‖δ x‖ ^ 2 = 1 ∧
      (Γ *ᵥ δ = (‖Γ‖ : ℂ) • δ ∨ (-Γ) *ᵥ δ = (‖Γ‖ : ℂ) • δ) := by
  have hsa : IsSelfAdjoint Γ := Matrix.isHermitian_iff_isSelfAdjoint.1 hΓ
  obtain ⟨k, hk, hnorm⟩ := spectrum.exists_nnnorm_eq_spectralRadius Γ
  rw [hsa.spectralRadius_eq_nnnorm] at hnorm
  rw [hΓ.spectrum_eq_image_range] at hk
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hk
  have habs : |hΓ.eigenvalues i| = ‖Γ‖ := by
    have h := congrArg NNReal.toReal (ENNReal.coe_injective hnorm)
    simpa [coe_nnnorm, Complex.norm_real] using h
  have hvec := hΓ.mulVec_eigenvectorBasis i
  refine ⟨⇑(hΓ.eigenvectorBasis i), ?_, ?_⟩
  · have h := hΓ.eigenvectorBasis.orthonormal.1 i
    rw [← EuclideanSpace.norm_sq_eq, h]
    simp
  · rcases abs_eq (norm_nonneg Γ) |>.1 habs with h | h
    · left
      rw [hvec, h]
      ext x
      simp
    · right
      rw [Matrix.neg_mulVec, hvec, h]
      ext x
      simp

end

end QCertBench.ADVGEN
