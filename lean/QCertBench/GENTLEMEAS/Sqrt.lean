import QCertBench.GENTLEMEAS.Statement
import QCertBench.FIDELITY.Basic

/-!
# GENTLEMEAS: `X ≤ √X` for `0 ≤ X ≤ 1`

Winter's last step in Lemma 9, "`X ≤ Y`" with `Y = √X`. The eigenvalues of `X` lie in `[0, 1]`
(`eigenvalues_le_one`, from `1 − X ⪰ 0` at the eigenvectors), and `√X − X` is the functional calculus
of `t ↦ √t − t`, which is nonnegative on `[0, 1]` (Mathlib's `cfc_sub`, `cfc_nonneg`).
-/

namespace QCertBench.GENTLEMEAS

open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The eigenvalues of `X` with `0 ≤ X ≤ 1` are at most `1`. -/
lemma eigenvalues_le_one {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (h1 : (1 - X).PosSemidef) (i : ι) :
    hX.isHermitian.eigenvalues i ≤ 1 := by
  set e := hX.isHermitian.eigenvectorBasis i with he
  have h := h1.re_dotProduct_nonneg e.ofLp
  rw [sub_mulVec, one_mulVec, dotProduct_sub, map_sub] at h
  have hn : RCLike.re (star e.ofLp ⬝ᵥ e.ofLp) = 1 := by
    have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) e
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
      (hX.isHermitian.eigenvectorBasis.orthonormal.1 i), one_pow] at h2
    exact h2
  rw [hX.isHermitian.eigenvalues_eq i]
  linarith

/-- **`√X − X ⪰ 0`** for `0 ≤ X ≤ 1`. -/
theorem posSemidef_sqrt_sub {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (h1 : (1 - X).PosSemidef) :
    (cfc Real.sqrt X - X).PosSemidef := by
  have hH := hX.isHermitian
  have heq : cfc Real.sqrt X - X = cfc (fun t : ℝ => Real.sqrt t - t) X := by
    rw [cfc_sub Real.sqrt (fun t : ℝ => t) X, cfc_id' ℝ X]
  rw [heq, ← Matrix.nonneg_iff_posSemidef]
  apply cfc_nonneg
  intro x hx
  obtain ⟨i, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hx
  have h0 : 0 ≤ hH.eigenvalues i := hX.eigenvalues_nonneg i
  have hle : hH.eigenvalues i ≤ 1 := eigenvalues_le_one hX h1 i
  have hs : hH.eigenvalues i ≤ Real.sqrt (hH.eigenvalues i) := by
    rw [Real.le_sqrt h0 h0]
    nlinarith
  linarith

end QCertBench.GENTLEMEAS
