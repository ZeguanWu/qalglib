import QCertBench.DILATION.Defs

/-!
# DILATION: sanity checks (not claims of the item)

The frozen `dilation` is the block matrix of HHL Eq. (1): its four blocks are `0`, `A`, `A†` and
`0` (`dilation_toBlocks₁₁` … `dilation_toBlocks₂₂`), entry by entry (`dilation_apply_inl_inl` …),
and it has size `M + N` for `A ∈ ℂ^{M×N}`. A concrete `1 × 2` example checks the placement of `A`
and of the conjugate transpose.
-/

namespace QCertBench.DILATION

open Matrix

variable {m n : Type*} (A : Matrix m n ℂ)

lemma dilation_toBlocks₁₁ : (dilation A).toBlocks₁₁ = 0 := by simp [dilation]
lemma dilation_toBlocks₁₂ : (dilation A).toBlocks₁₂ = A := by simp [dilation]
lemma dilation_toBlocks₂₁ : (dilation A).toBlocks₂₁ = Aᴴ := by simp [dilation]
lemma dilation_toBlocks₂₂ : (dilation A).toBlocks₂₂ = 0 := by simp [dilation]

lemma dilation_apply_inl_inl (i j : m) : dilation A (Sum.inl i) (Sum.inl j) = 0 := rfl
lemma dilation_apply_inl_inr (i : m) (j : n) : dilation A (Sum.inl i) (Sum.inr j) = A i j := rfl
lemma dilation_apply_inr_inl (i : n) (j : m) :
    dilation A (Sum.inr i) (Sum.inl j) = star (A j i) := rfl
lemma dilation_apply_inr_inr (i j : n) : dilation A (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- For `A ∈ ℂ^{M×N}` the dilation has size `M + N`. -/
lemma card_index (M N : ℕ) : Fintype.card (Fin M ⊕ Fin N) = M + N := by simp

/-- A concrete case: `A = (1  2i)`, a `1 × 2` matrix. The dilation has `A` in its first row and the
conjugate column `(1, -2i)` in its first column. -/
example :
    let A : Matrix (Fin 1) (Fin 2) ℂ := !![1, 2 * Complex.I]
    dilation A (Sum.inl 0) (Sum.inr 1) = 2 * Complex.I ∧
      dilation A (Sum.inr 1) (Sum.inl 0) = -(2 * Complex.I) ∧
      dilation A (Sum.inr 0) (Sum.inr 1) = 0 := by
  refine ⟨rfl, ?_, rfl⟩
  show star (2 * Complex.I) = -(2 * Complex.I)
  simp

end QCertBench.DILATION
