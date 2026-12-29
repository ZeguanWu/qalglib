import QAlgLib.CSD.Gram

/-!
# CSD: block-matrix and reindexing lemmas

Helpers for the proof of TT23 Theorem 1 (arXiv:2302.14324v2): rectangular unitaries
(`IsUnitaryR`) under products, adjoints, block sums and reindexing; the algebra of `blk3`; the
complex form of `csdForm`; and the two forms of the Gram lemma of `QAlgLib.CSD.Gram` that the
proof uses:
* `exists_back`: `X†X = diag(0, C², I)` gives `V` with `V†X = diag(0, C, I)` (for `V₁`);
* `exists_front`: `X†X = diag(I, S², 0)` gives `V` with `V†X = diag(I, S, 0)` (for `V₂`, `W₂`).
-/

namespace QAlgLib.CSD

open Matrix

noncomputable section

section Unitary

variable {R T T' S : Type*} [Fintype R] [Fintype T] [Fintype T'] [Fintype S]
  [DecidableEq R] [DecidableEq T] [DecidableEq T'] [DecidableEq S]

/-- A rectangular unitary has as many rows as columns. -/
lemma IsUnitaryR.card_eq {V : Matrix R T ℂ} (hV : IsUnitaryR V) :
    Fintype.card R = Fintype.card T := by
  have h := trace_mul_comm Vᴴ V
  rw [hV.1, hV.2, trace_one, trace_one] at h
  exact_mod_cast h.symm

/-- Relabelling the columns of a unitary by an equivalence keeps it unitary. -/
lemma IsUnitaryR.submatrix_right {V : Matrix R T ℂ} (hV : IsUnitaryR V) (e : T' ≃ T) :
    IsUnitaryR (V.submatrix id e) := by
  constructor
  · rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hV.1,
      submatrix_one_equiv]
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, hV.2, submatrix_id_id]

lemma IsUnitaryR.mul {V : Matrix R T ℂ} {W : Matrix T S ℂ} (hV : IsUnitaryR V)
    (hW : IsUnitaryR W) : IsUnitaryR (V * W) := by
  constructor
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV.1, Matrix.one_mul, hW.1]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW.2, Matrix.one_mul, hV.2]

lemma IsUnitaryR.conjTranspose {V : Matrix R T ℂ} (hV : IsUnitaryR V) : IsUnitaryR Vᴴ :=
  ⟨by rw [conjTranspose_conjTranspose, hV.2], by rw [conjTranspose_conjTranspose, hV.1]⟩

lemma IsUnitaryR.fromBlocks {R₂ T₂ : Type*} [Fintype R₂] [Fintype T₂] [DecidableEq R₂]
    [DecidableEq T₂] {V₁ : Matrix R T ℂ} {V₂ : Matrix R₂ T₂ ℂ} (h₁ : IsUnitaryR V₁)
    (h₂ : IsUnitaryR V₂) : IsUnitaryR (Matrix.fromBlocks V₁ 0 0 V₂) := by
  constructor
  · rw [fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [h₁.1, h₂.1, fromBlocks_one]
  · rw [fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [h₁.2, h₂.2, fromBlocks_one]

/-- A square `IsUnitaryR` matrix is in Mathlib's unitary group. -/
lemma IsUnitaryR.mem_unitaryGroup {V : Matrix R R ℂ} (hV : IsUnitaryR V) :
    V ∈ unitaryGroup R ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact hV.1

/-- `X P M Q† = X M Y†` after relabelling the inner indices by equivalences. -/
lemma triple_submatrix {C T₂ S₂ : Type*} [Fintype T₂] [Fintype S₂] (X : Matrix R T ℂ)
    (M : Matrix T S ℂ) (Y : Matrix C S ℂ) (e : T₂ ≃ T) (f : S₂ ≃ S) :
    X.submatrix id e * M.submatrix e f * (Y.submatrix id f)ᴴ = X * M * Yᴴ := by
  rw [submatrix_mul_equiv, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]

end Unitary

section Blk3

variable {α : Type*} {p q k r t p' q' t' : Type*}

lemma blk3_mul [Semiring α] [Fintype q] [Fintype k] [Fintype t] (X : Matrix p q α)
    (Y : Matrix k k α) (Z : Matrix r t α) (X' : Matrix q q' α) (Y' : Matrix k k α)
    (Z' : Matrix t t' α) : blk3 X Y Z * blk3 X' Y' Z' = blk3 (X * X') (Y * Y') (Z * Z') := by
  simp [blk3, fromBlocks_multiply]

lemma blk3_conjTranspose [AddMonoid α] [StarAddMonoid α] (X : Matrix p q α)
    (Y : Matrix k k α) (Z : Matrix r t α) : (blk3 X Y Z)ᴴ = blk3 Xᴴ Yᴴ Zᴴ := by
  simp [blk3, fromBlocks_conjTranspose]

end Blk3

/-- The complex form of TT23 Eq. (1). -/
lemma csdForm_map {A B K M E : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq K]
    [DecidableEq M] [DecidableEq E] (C S : K → ℝ) :
    (csdForm A B M E C S).map (fun x : ℝ => (x : ℂ)) =
      fromBlocks (blk3 0 (diagonal fun j => (C j : ℂ)) 1) (blk3 1 (diagonal fun j => (S j : ℂ)) 0)
        (blk3 1 (diagonal fun j => (S j : ℂ)) 0) (blk3 0 (-diagonal fun j => (C j : ℂ)) (-1)) := by
  ext ((i|i|i)|(i|i|i)) ((j|j|j)|(j|j|j)) <;>
    simp [csdForm, blk3, diagonal_apply, one_apply] <;> split_ifs <;> simp

section Wrappers

variable {R B K M : Type*} [Fintype R] [Fintype B] [Fintype K] [Fintype M]
  [DecidableEq R] [DecidableEq B] [DecidableEq K] [DecidableEq M]

/-- **The Gram lemma for `D₁₁ = diag(0, C, I)`** (the SVD of `U₁₁`): if
`X†X = diag(0, C², I)` with `C > 0`, there are `a` with `|R| = a + |K| + |M|` and a unitary `V`
with `V†X = diag(0, C, I)`. -/
lemma exists_back (X : Matrix R (B ⊕ K ⊕ M) ℂ) (c : K → ℝ) (hc : ∀ j, 0 < c j)
    (hX : Xᴴ * X = blk3 0 (diagonal fun j => (c j : ℂ) ^ 2) 1) :
    ∃ a : ℕ, Fintype.card R = a + (Fintype.card K + Fintype.card M) ∧
      ∃ V : Matrix R (Fin a ⊕ K ⊕ M) ℂ, IsUnitaryR V ∧
        Vᴴ * X = blk3 0 (diagonal fun j => (c j : ℂ)) 1 := by
  classical
  let y : K ⊕ M → ℝ := Sum.elim c fun _ => 1
  have hy : ∀ n, 0 < y n := by rintro (j | j) <;> simp [y, hc]
  let σ := Equiv.sumComm (K ⊕ M) B
  let X' := X.submatrix id σ
  have hX' : X'ᴴ * X' = fromBlocks (diagonal fun n => ((y n : ℂ) ^ 2)) 0 0 0 := by
    have h : X'ᴴ * X' = (Xᴴ * X).submatrix σ σ := by
      simp only [X', conjTranspose_submatrix]
      rw [← submatrix_mul _ _ _ _ _ Function.bijective_id]
    rw [h, hX]
    ext ((j|j)|i) ((j'|j')|i') <;> simp [σ, y, blk3, diagonal_apply, one_apply]
  have hle := card_le_of_gram X' y hy hX'
  simp only [Fintype.card_sum] at hle
  refine ⟨Fintype.card R - (Fintype.card K + Fintype.card M), by omega, ?_⟩
  obtain ⟨V', hV', hV'X⟩ := exists_isUnitaryR_of_gram
    (P := Fin (Fintype.card R - (Fintype.card K + Fintype.card M))) X' y hy
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega) hX'
  refine ⟨V'.submatrix id (Equiv.sumComm _ (K ⊕ M)), hV'.submatrix_right _, ?_⟩
  have h : (V'.submatrix id (Equiv.sumComm _ (K ⊕ M)))ᴴ * X =
      (V'ᴴ * X').submatrix (Equiv.sumComm _ _) σ.symm := by
    ext i j
    simp [X', mul_apply, σ]
  rw [h, hV'X]
  ext (i|j|j) (i'|j'|j') <;> simp [σ, blk3, diagonal_apply, y, one_apply]

/-- **The Gram lemma for `D₂₁ = diag(I, S, 0)`** (TT23's QR step): if `X†X = diag(I, S², 0)` with
`S > 0`, there are `e` with `|R| = |P| + |K| + e` and a unitary `V` with
`V†X = diag(I, S, 0)`. -/
lemma exists_front (X : Matrix R (B ⊕ K ⊕ M) ℂ) (s : K → ℝ) (hs : ∀ j, 0 < s j)
    (hX : Xᴴ * X = blk3 1 (diagonal fun j => (s j : ℂ) ^ 2) 0) :
    ∃ e : ℕ, Fintype.card R = Fintype.card B + (Fintype.card K + e) ∧
      ∃ V : Matrix R (B ⊕ K ⊕ Fin e) ℂ, IsUnitaryR V ∧
        Vᴴ * X = blk3 1 (diagonal fun j => (s j : ℂ)) 0 := by
  classical
  let y : B ⊕ K → ℝ := Sum.elim (fun _ => 1) s
  have hy : ∀ n, 0 < y n := by rintro (j | j) <;> simp [y, hs]
  let σ := Equiv.sumAssoc B K M
  let X' := X.submatrix id σ
  have hX' : X'ᴴ * X' = fromBlocks (diagonal fun n => ((y n : ℂ) ^ 2)) 0 0 0 := by
    have h : X'ᴴ * X' = (Xᴴ * X).submatrix σ σ := by
      simp only [X', conjTranspose_submatrix]
      rw [← submatrix_mul _ _ _ _ _ Function.bijective_id]
    rw [h, hX]
    ext ((i|j)|i') ((i''|j')|i''') <;> simp [σ, y, blk3, diagonal_apply, one_apply]
  have hle := card_le_of_gram X' y hy hX'
  simp only [Fintype.card_sum] at hle
  refine ⟨Fintype.card R - (Fintype.card B + Fintype.card K), by omega, ?_⟩
  obtain ⟨V', hV', hV'X⟩ := exists_isUnitaryR_of_gram
    (P := Fin (Fintype.card R - (Fintype.card B + Fintype.card K))) X' y hy
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega) hX'
  refine ⟨V'.submatrix id (Equiv.sumAssoc B K _).symm, hV'.submatrix_right _, ?_⟩
  have h : (V'.submatrix id (Equiv.sumAssoc B K _).symm)ᴴ * X =
      (V'ᴴ * X').submatrix (Equiv.sumAssoc B K _).symm σ.symm := by
    ext i j
    simp [X', mul_apply, σ]
  rw [h, hV'X]
  ext (i|j|j) (i'|j'|j') <;> simp [σ, blk3, diagonal_apply, y, one_apply]

end Wrappers

end

end QAlgLib.CSD
