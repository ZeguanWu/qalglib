import QAlgLib.CSD.Statement

/-!
# CSD: unitaries from Gram matrices (the QR step of TT23)

The construction used three times in the proof of TT23 Theorem 1 (arXiv:2302.14324v2, p. 4):
once for `V₁` in the singular value decomposition of `U₁₁`, and once each for `V₂` and `W₂`, which
TT23 obtains from QR decompositions of `U₂₁W₁` and `U₁₂†V₁` (reading choice R9 in
`items/CSD/ITEM.md`).

* `IsUnitaryR V`: `V†V = I` and `VV† = I` for a matrix whose rows and columns carry different
  (equinumerous) index types.
* `exists_isUnitaryR_of_gram`: if `X : R × (N ⊕ Q)` has Gram matrix `X†X = diag(y²) ⊕ 0` with
  `y > 0`, and `|N| + |P| = |R|`, there is a unitary `V : R × (N ⊕ P)` with `V†X = diag(y) ⊕ 0`.
  The columns `X_n / y_n` are orthonormal; they are completed to an orthonormal basis of `ℂ^R`
  (Mathlib's `Orthonormal.exists_orthonormalBasis_extension_of_card_eq`, as item SVD's polar
  construction) and `V` has the basis as columns. This `V` is a QR decomposition of `X`.
* `card_le_of_gram`: under the same Gram hypothesis, `|N| ≤ |R|`.
-/

namespace QAlgLib.CSD

open Matrix
open scoped InnerProductSpace

noncomputable section

/-- A unitary matrix between two (equinumerous) index types: `V†V = I` and `VV† = I`. -/
def IsUnitaryR {R T : Type*} [Fintype R] [Fintype T] [DecidableEq R] [DecidableEq T]
    (V : Matrix R T ℂ) : Prop :=
  Vᴴ * V = 1 ∧ V * Vᴴ = 1

section Columns

variable {R ι κ : Type*} [Fintype R]

/-- The `j`-th column of `X`, as a vector of `ℂ^R`. -/
def col' (X : Matrix R ι ℂ) (j : ι) : EuclideanSpace ℂ R :=
  WithLp.toLp 2 fun r => X r j

/-- `⟨X_i, Y_j⟩ = (X†Y)_ij`. -/
lemma inner_col' (X : Matrix R ι ℂ) (Y : Matrix R κ ℂ) (i : ι) (j : κ) :
    ⟪col' X i, col' Y j⟫_ℂ = (Xᴴ * Y) i j := by
  simp only [col', EuclideanSpace.inner_toLp_toLp, dotProduct, mul_apply, conjTranspose_apply,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

end Columns

section Gram

variable {R N P Q : Type*} [Fintype R] [Fintype N] [Fintype P] [Fintype Q]
  [DecidableEq R] [DecidableEq N] [DecidableEq P] [DecidableEq Q]

/-- The normalized columns `X_n / y_n` are orthonormal when `X†X = diag(y²) ⊕ 0`. -/
lemma orthonormal_normalized_cols (X : Matrix R (N ⊕ Q) ℂ) (y : N → ℝ) (hy : ∀ n, 0 < y n)
    (hX : Xᴴ * X = fromBlocks (diagonal fun n => ((y n : ℂ) ^ 2)) 0 0 0) :
    Orthonormal ℂ fun n => ((y n : ℂ))⁻¹ • col' X (Sum.inl n) := by
  rw [orthonormal_iff_ite]
  intro n n'
  rw [inner_smul_left, inner_smul_right, inner_col', hX, fromBlocks_apply₁₁, diagonal_apply]
  by_cases h : n = n'
  · subst h
    have hy0 : (y n : ℂ) ≠ 0 := by exact_mod_cast (hy n).ne'
    simp only [ite_true, map_inv₀, Complex.conj_ofReal]
    field_simp
  · simp [h]

/-- `|N| ≤ |R|` when `X : R × (N ⊕ Q)` has Gram matrix `diag(y²) ⊕ 0` with `y > 0`. -/
lemma card_le_of_gram (X : Matrix R (N ⊕ Q) ℂ) (y : N → ℝ) (hy : ∀ n, 0 < y n)
    (hX : Xᴴ * X = fromBlocks (diagonal fun n => ((y n : ℂ) ^ 2)) 0 0 0) :
    Fintype.card N ≤ Fintype.card R := by
  have h := (orthonormal_normalized_cols X y hy hX).linearIndependent.fintype_card_le_finrank
  rwa [finrank_euclideanSpace] at h

/-- A column of `X` whose Gram entry is `0` is the zero vector. -/
lemma col'_eq_zero {ι : Type*} [Fintype ι] (X : Matrix R ι ℂ) (j : ι) (h : (Xᴴ * X) j j = 0) :
    col' X j = 0 :=
  inner_self_eq_zero.mp (by rw [inner_col', h])

/-- **The QR step.** If `X†X = diag(y²) ⊕ 0` with `y > 0` and `|R| = |N| + |P|`, then there is a
unitary `V : R × (N ⊕ P)` with `V†X = diag(y) ⊕ 0`. -/
theorem exists_isUnitaryR_of_gram (X : Matrix R (N ⊕ Q) ℂ) (y : N → ℝ) (hy : ∀ n, 0 < y n)
    (hcard : Fintype.card R = Fintype.card (N ⊕ P))
    (hX : Xᴴ * X = fromBlocks (diagonal fun n => ((y n : ℂ) ^ 2)) 0 0 0) :
    ∃ V : Matrix R (N ⊕ P) ℂ, IsUnitaryR V ∧
      Vᴴ * X = fromBlocks (diagonal fun n => (y n : ℂ)) 0 0 0 := by
  classical
  set u : N → EuclideanSpace ℂ R := fun n => ((y n : ℂ))⁻¹ • col' X (Sum.inl n) with hu
  have hon := orthonormal_normalized_cols X y hy hX
  let v : N ⊕ P → EuclideanSpace ℂ R := Sum.elim u 0
  let s : Set (N ⊕ P) := Set.range Sum.inl
  have hs : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, n, rfl⟩ ⟨_, n', rfl⟩
    refine (orthonormal_iff_ite.mp hon n n').trans ?_
    simp [Subtype.ext_iff]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace, hcard]) hs
  have hbn : ∀ n, b (Sum.inl n) = u n := fun n => hb _ ⟨n, rfl⟩
  let V : Matrix R (N ⊕ P) ℂ := Matrix.of fun r i => b i r
  have hcolV : ∀ i, col' V i = b i := fun i => rfl
  have hVV : Vᴴ * V = 1 := by
    ext i j
    rw [← inner_col', hcolV, hcolV, orthonormal_iff_ite.mp b.orthonormal, one_apply]
  refine ⟨V, ⟨hVV, ?_⟩, ?_⟩
  · let φ : R ≃ N ⊕ P := Fintype.equivOfCardEq hcard
    have h1 : (V.submatrix id φ)ᴴ * V.submatrix id φ = 1 := by
      rw [conjTranspose_submatrix, <- submatrix_mul _ _ _ _ _ Function.bijective_id, hVV,
        submatrix_one_equiv]
    have h2 := mul_eq_one_comm.mp h1
    rwa [conjTranspose_submatrix, <- submatrix_mul _ _ _ _ _ φ.bijective, submatrix_id_id] at h2
  · have hcolX : ∀ n, col' X (Sum.inl n) = (y n : ℂ) • b (Sum.inl n) := by
      intro n
      have hy0 : (y n : ℂ) ≠ 0 := by exact_mod_cast (hy n).ne'
      rw [hbn, hu, smul_smul, mul_inv_cancel₀ hy0, one_smul]
    have hcol0 : ∀ q, col' X (Sum.inr q) = 0 := fun q =>
      col'_eq_zero X _ (by rw [hX, fromBlocks_apply₂₂, Matrix.zero_apply])
    ext i (n | q)
    · rw [← inner_col', hcolV, hcolX, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
      rcases i with i | p
      · by_cases h : n = i <;> simp [diagonal_apply, h, eq_comm]
      · simp
    · rw [← inner_col', hcol0, inner_zero_right]
      rcases i with i | p <;> simp

end Gram

end

end QAlgLib.CSD
