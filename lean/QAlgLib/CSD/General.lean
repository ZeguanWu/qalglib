import QAlgLib.CSD.D22

/-!
# CSD: TT23 Theorem 1 over any finite index types

The proof of TT23 Theorem 1 (arXiv:2302.14324v2, pp. 4–5) for a unitary
`U = (U₁₁ U₁₂; U₂₁ U₂₂)` with blocks indexed by any finite types `R₁, R₂` (rows) and `C₁, C₂`
(columns). The unitaries `V_i`, `W_j` come out with columns indexed by the parts of Eq. (1)
(`Fin a ⊕ Fin k ⊕ Fin m` and so on); `QAlgLib.CSD.Main` turns them into square unitaries over
`Fin r_i`, `Fin c_j`.

1. `spectral_step` (TT23: "Let `V₁D₁₁W₁†` be a SVD of `U₁₁`", and "all its singular values are
   between zero and one"): the spectral theorem for `U₁₁†U₁₁` gives `W₁`, with the eigenvalues
   sorted into `= 0` (`b` of them), `∈ (0, 1)` (`k`) and `= 1` (`m`); `C_j = √λ_j`,
   `S_j = √(1 − λ_j)`; then `(U₁₁W₁)†(U₁₁W₁) = diag(0, C², I)` and, from `U₁₁†U₁₁ + U₂₁†U₂₁ = I`,
   `(U₂₁W₁)†(U₂₁W₁) = diag(I, S², 0)`.
2. `csd_blocks`: `V₁` from `exists_back` (the rest of the SVD of `U₁₁`); `V₂` from `exists_front`
   on `U₂₁W₁` and `W₂` from `exists_front` on `U₁₂†V₁` (TT23's QR step, reading choice R9);
   `D = V†UW` is unitary, so `d22_form` gives `D₂₂ = diag(0, −C, Q)` with `Q` unitary; the
   rotation `W₂ ← W₂ diag(I, I, −Q†)` (TT23's last sentence) makes `D₂₂ = diag(0, −C, −I)` and
   leaves `D₁₂` unchanged.
3. `csd_general`: the same for any `U` on `(R₁ ⊕ R₂) × (C₁ ⊕ C₂)`.
-/

namespace QAlgLib.CSD

open Matrix
open scoped ComplexOrder

noncomputable section

/-- `I − diag(0, C², I) = diag(I, S², 0)` when `S² = 1 − C²`. -/
lemma one_sub_blk3 {P K M : Type*} [Fintype P] [Fintype K] [Fintype M] [DecidableEq P]
    [DecidableEq K] [DecidableEq M] (C S : K → ℝ) (h : ∀ j, (S j : ℂ) ^ 2 = 1 - (C j : ℂ) ^ 2) :
    (1 : Matrix (P ⊕ K ⊕ M) (P ⊕ K ⊕ M) ℂ) - blk3 0 (diagonal fun j => (C j : ℂ) ^ 2) 1 =
      blk3 1 (diagonal fun j => (S j : ℂ) ^ 2) 0 := by
  ext (i|j|l) (i'|j'|l') <;> simp [blk3, one_apply, diagonal_apply, h] <;> split_ifs <;> simp_all

/-- The Gram matrix of `XW` after relabelling the columns of `W`. -/
lemma gram_mul_submatrix {R C T : Type*} [Fintype R] [Fintype C] [Fintype T] (X : Matrix R C ℂ)
    (W : Matrix C C ℂ) (f : T ≃ C) :
    (X * W.submatrix id f)ᴴ * (X * W.submatrix id f) = (Wᴴ * (Xᴴ * X) * W).submatrix f f := by
  have h : X * W.submatrix id f = (X * W).submatrix id f := by
    ext i j
    simp [mul_apply]
  rw [h, conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    conjTranspose_mul]
  simp only [Matrix.mul_assoc]

variable {R₁ R₂ C₁ C₂ : Type*} [Fintype R₁] [Fintype R₂] [Fintype C₁] [Fintype C₂]
  [DecidableEq R₁] [DecidableEq R₂] [DecidableEq C₁] [DecidableEq C₂]

/-- **Step 1: the singular value decomposition of `U₁₁`, sorted** (TT23 p. 4). -/
theorem spectral_step (U₁₁ : Matrix R₁ C₁ ℂ) (U₂₁ : Matrix R₂ C₁ ℂ)
    (hG : U₁₁ᴴ * U₁₁ + U₂₁ᴴ * U₂₁ = 1) :
    ∃ (b k m : ℕ) (C S : Fin k → ℝ) (W₁ : Matrix C₁ (Fin b ⊕ Fin k ⊕ Fin m) ℂ),
      (∀ j, 0 < C j ∧ C j < 1) ∧ (∀ j, 0 < S j ∧ S j < 1) ∧ (∀ j, C j ^ 2 + S j ^ 2 = 1) ∧
      IsUnitaryR W₁ ∧
      (U₁₁ * W₁)ᴴ * (U₁₁ * W₁) = blk3 0 (diagonal fun j => (C j : ℂ) ^ 2) 1 ∧
      (U₂₁ * W₁)ᴴ * (U₂₁ * W₁) = blk3 1 (diagonal fun j => (S j : ℂ) ^ 2) 0 := by
  classical
  have hH := isHermitian_conjTranspose_mul_self U₁₁
  set l := hH.eigenvalues with hl
  set Wf : Matrix C₁ C₁ ℂ := (hH.eigenvectorUnitary : Matrix C₁ C₁ ℂ) with hWf
  have hWfU : IsUnitaryR Wf := by
    rw [IsUnitaryR, ← star_eq_conjTranspose]
    exact ⟨Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2,
      Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2⟩
  have hdiag : Wfᴴ * (U₁₁ᴴ * U₁₁) * Wf = diagonal fun i => (l i : ℂ) := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [Function.comp_def, star_eq_conjTranspose] using h
  -- `U₁₁†U₁₁` and `U₂₁†U₂₁` after the change of basis
  have hY : Wfᴴ * (U₂₁ᴴ * U₂₁) * Wf = 1 - diagonal fun i => (l i : ℂ) := by
    have h : U₂₁ᴴ * U₂₁ = 1 - U₁₁ᴴ * U₁₁ := by rw [← hG]; abel
    rw [h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hWfU.1, hdiag]
  -- the eigenvalues lie in `[0, 1]`
  have hl0 : ∀ i, 0 ≤ l i := (posSemidef_conjTranspose_mul_self U₁₁).eigenvalues_nonneg
  have hl1 : ∀ i, l i ≤ 1 := by
    intro i
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (col' (U₂₁ * Wf) i)
    rw [inner_col', conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U₂₁ᴴ,
      ← Matrix.mul_assoc, hY] at h
    have h' := congrArg Complex.re h
    simp [diagonal_apply, ← Complex.ofReal_pow] at h'
    nlinarith [sq_nonneg ‖col' (U₂₁ * Wf) i‖]
  -- sort the eigenvalues into `= 0`, `∈ (0, 1)`, `= 1`
  let e' : {i // l i = 0} ⊕ ({x : {i // ¬ l i = 0} // l x.1 ≠ 1} ⊕
      {x : {i // ¬ l i = 0} // ¬ l x.1 ≠ 1}) ≃ C₁ :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCompl fun x : {i // ¬ l i = 0} => l x.1 ≠ 1)).trans
      (Equiv.sumCompl fun i => l i = 0)
  let eC : Fin (Fintype.card {i // l i = 0}) ⊕ Fin (Fintype.card {x : {i // ¬ l i = 0} // l x.1 ≠ 1})
      ⊕ Fin (Fintype.card {x : {i // ¬ l i = 0} // ¬ l x.1 ≠ 1}) ≃ C₁ :=
    (Equiv.sumCongr (Fintype.equivFin _).symm
      (Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm)).trans e'
  have hμ0 : ∀ x, l (eC (Sum.inl x)) = 0 := fun x => by
    simp [eC, e', ((Fintype.equivFin {i // l i = 0}).symm x).2]
  have hμK : ∀ x, 0 < l (eC (Sum.inr (Sum.inl x))) ∧ l (eC (Sum.inr (Sum.inl x))) < 1 := by
    intro x
    set y := (Fintype.equivFin {x : {i // ¬ l i = 0} // l x.1 ≠ 1}).symm x
    have h0 : l (eC (Sum.inr (Sum.inl x))) = l y.1.1 := by simp [eC, e', y]
    rw [h0]
    exact ⟨lt_of_le_of_ne (hl0 _) (Ne.symm y.1.2), lt_of_le_of_ne (hl1 _) y.2⟩
  have hμM : ∀ x, l (eC (Sum.inr (Sum.inr x))) = 1 := by
    intro x
    set y := (Fintype.equivFin {x : {i // ¬ l i = 0} // ¬ l x.1 ≠ 1}).symm x
    have h0 : l (eC (Sum.inr (Sum.inr x))) = l y.1.1 := by simp [eC, e', y]
    rw [h0]
    exact not_not.mp y.2
  set μ : Fin (Fintype.card {x : {i // ¬ l i = 0} // l x.1 ≠ 1}) → ℝ :=
    fun j => l (eC (Sum.inr (Sum.inl j))) with hμ
  refine ⟨_, _, _, fun j => √(μ j), fun j => √(1 - μ j), Wf.submatrix id eC, ?_, ?_, ?_,
    hWfU.submatrix_right eC, ?_, ?_⟩
  · intro j
    obtain ⟨h0, h1⟩ := hμK j
    exact ⟨Real.sqrt_pos.mpr h0, (Real.sqrt_lt' one_pos).mpr (by simpa using h1)⟩
  · intro j
    obtain ⟨h0, h1⟩ := hμK j
    exact ⟨Real.sqrt_pos.mpr (by linarith), (Real.sqrt_lt' one_pos).mpr (by simp; linarith)⟩
  · intro j
    obtain ⟨h0, h1⟩ := hμK j
    rw [Real.sq_sqrt h0.le, Real.sq_sqrt (by linarith)]
    ring
  · rw [gram_mul_submatrix U₁₁ Wf eC, hdiag, submatrix_diagonal_equiv]
    ext (i|j|j) (i'|j'|j') <;>
      simp [blk3, diagonal_apply, one_apply, hμ0, hμM, μ, ← Complex.ofReal_pow,
        Real.sq_sqrt (hμK _).1.le]
  · rw [gram_mul_submatrix U₂₁ Wf eC, hY]
    ext (i|j|j) (i'|j'|j') <;>
      simp [blk3, one_apply, diagonal_apply, hμ0, hμM, μ, ← Complex.ofReal_pow,
        Real.sq_sqrt (sub_nonneg.mpr (hμK _).2.le)] <;>
      split_ifs <;> simp

/-- **TT23 Theorem 1 for a unitary given by its blocks.** -/
theorem csd_blocks (U₁₁ : Matrix R₁ C₁ ℂ) (U₁₂ : Matrix R₁ C₂ ℂ) (U₂₁ : Matrix R₂ C₁ ℂ)
    (U₂₂ : Matrix R₂ C₂ ℂ) (hU : IsUnitaryR (fromBlocks U₁₁ U₁₂ U₂₁ U₂₂)) :
    ∃ (a b k m e : ℕ) (C S : Fin k → ℝ) (V₁ : Matrix R₁ (Fin a ⊕ Fin k ⊕ Fin m) ℂ)
      (V₂ : Matrix R₂ (Fin b ⊕ Fin k ⊕ Fin e) ℂ) (W₁ : Matrix C₁ (Fin b ⊕ Fin k ⊕ Fin m) ℂ)
      (W₂ : Matrix C₂ (Fin a ⊕ Fin k ⊕ Fin e) ℂ),
      (∀ j, 0 < C j ∧ C j < 1) ∧ (∀ j, 0 < S j ∧ S j < 1) ∧ (∀ j, C j ^ 2 + S j ^ 2 = 1) ∧
      IsUnitaryR V₁ ∧ IsUnitaryR V₂ ∧ IsUnitaryR W₁ ∧ IsUnitaryR W₂ ∧
      fromBlocks U₁₁ U₁₂ U₂₁ U₂₂ = fromBlocks V₁ 0 0 V₂ *
        (csdForm (Fin a) (Fin b) (Fin m) (Fin e) C S).map (fun x : ℝ => (x : ℂ)) *
        (fromBlocks W₁ 0 0 W₂)ᴴ := by
  classical
  have hG₁ : U₁₁ᴴ * U₁₁ + U₂₁ᴴ * U₂₁ = 1 := by
    have h := hU.1
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at h
    exact h.1
  have hG₂ : U₁₁ * U₁₁ᴴ + U₁₂ * U₁₂ᴴ = 1 := by
    have h := hU.2
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at h
    exact h.1
  obtain ⟨b, k, m, C, S, W₁, hC, hS, hCS, hW₁, hX₁, hX₂⟩ := spectral_step U₁₁ U₂₁ hG₁
  have hS2 : ∀ j, (S j : ℂ) ^ 2 = 1 - (C j : ℂ) ^ 2 := fun j => by
    have h := hCS j
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    congr 1
    linarith
  -- the rest of the SVD of `U₁₁`: `V₁`
  obtain ⟨a, ha, V₁, hV₁, hV₁X⟩ := exists_back (U₁₁ * W₁) C (fun j => (hC j).1) hX₁
  -- TT23's QR step for `U₂₁W₁`: `V₂`
  obtain ⟨e, he, V₂, hV₂, hV₂X⟩ := exists_front (U₂₁ * W₁) S (fun j => (hS j).1) hX₂
  -- TT23's QR step for `U₁₂†V₁`: `W₂`
  set D₁₁ : Matrix (Fin a ⊕ Fin k ⊕ Fin m) (Fin b ⊕ Fin k ⊕ Fin m) ℂ :=
    blk3 0 (diagonal fun j => (C j : ℂ)) 1 with hD₁₁def
  have h11 : V₁ᴴ * U₁₁ = D₁₁ * W₁ᴴ := by
    rw [← hV₁X, Matrix.mul_assoc, Matrix.mul_assoc, hW₁.2, Matrix.mul_one]
  have hX₃ : (U₁₂ᴴ * V₁)ᴴ * (U₁₂ᴴ * V₁) = blk3 1 (diagonal fun j => (S j : ℂ) ^ 2) 0 := by
    have h12 : U₁₂ * U₁₂ᴴ = 1 - U₁₁ * U₁₁ᴴ := by rw [← hG₂]; abel
    calc (U₁₂ᴴ * V₁)ᴴ * (U₁₂ᴴ * V₁) = V₁ᴴ * (U₁₂ * U₁₂ᴴ) * V₁ := by
          simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 - (V₁ᴴ * U₁₁) * (V₁ᴴ * U₁₁)ᴴ := by
          rw [h12, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV₁.1, conjTranspose_mul,
            conjTranspose_conjTranspose]
          simp [Matrix.mul_assoc]
      _ = 1 - D₁₁ * (W₁ᴴ * W₁) * D₁₁ᴴ := by
          rw [h11, conjTranspose_mul, conjTranspose_conjTranspose]
          simp [Matrix.mul_assoc]
      _ = blk3 1 (diagonal fun j => (S j : ℂ) ^ 2) 0 := by
          rw [hW₁.1, Matrix.mul_one, hD₁₁def, blk3_conjTranspose, blk3_mul, ← one_sub_blk3 C S hS2]
          congr 2
          · simp
          · rw [diagonal_conjTranspose, diagonal_mul_diagonal]
            congr 1
            funext j
            simp [sq]
          · simp
  obtain ⟨e', he', W₂, hW₂, hW₂X⟩ := exists_front (U₁₂ᴴ * V₁) S (fun j => (hS j).1) hX₃
  -- the two sizes of the last block agree
  have hd := hU.card_eq
  have hc₁ := hW₁.card_eq
  simp only [Fintype.card_sum, Fintype.card_fin] at hd hc₁ ha he he'
  have hee : e' = e := by omega
  subst e'
  -- the blocks of `D = V†UW`
  have hD₁₁ : V₁ᴴ * U₁₁ * W₁ = blk3 0 (diagonal fun j => (C j : ℂ)) 1 := by
    rw [Matrix.mul_assoc, hV₁X]
  have hD₂₁ : V₂ᴴ * U₂₁ * W₁ = blk3 1 (diagonal fun j => (S j : ℂ)) 0 := by
    rw [Matrix.mul_assoc, hV₂X]
  have hD₁₂ : V₁ᴴ * U₁₂ * W₂ = blk3 1 (diagonal fun j => (S j : ℂ)) 0 := by
    have h := congrArg conjTranspose hW₂X
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, blk3_conjTranspose] at h
    rw [h]
    simp [diagonal_conjTranspose, Pi.star_def, Complex.star_def]
  have hVb := hV₁.fromBlocks hV₂
  have hWb := hW₁.fromBlocks hW₂
  have hD : (fromBlocks V₁ 0 0 V₂)ᴴ * fromBlocks U₁₁ U₁₂ U₂₁ U₂₂ * fromBlocks W₁ 0 0 W₂ =
      fromBlocks (V₁ᴴ * U₁₁ * W₁) (V₁ᴴ * U₁₂ * W₂) (V₂ᴴ * U₂₁ * W₁) (V₂ᴴ * U₂₂ * W₂) := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.mul_assoc]
  have hDu := (hVb.conjTranspose.mul hU).mul hWb
  rw [hD, hD₁₁, hD₁₂, hD₂₁] at hDu
  -- TT23's sketch for `D₂₂` (USYN-3)
  set P := V₂ᴴ * U₂₂ * W₂ with hPdef
  obtain ⟨hP, hQ⟩ := d22_form C S (fun j => (hS j).1.ne') P hDu
  set Q : Matrix (Fin e) (Fin e) ℂ :=
    Matrix.of fun e₁ e₂ => P (Sum.inr (Sum.inr e₁)) (Sum.inr (Sum.inr e₂)) with hQdef
  -- the rotation `W₂ ← W₂ diag(I, I, −Q†)`
  set Rm : Matrix (Fin a ⊕ Fin k ⊕ Fin e) (Fin a ⊕ Fin k ⊕ Fin e) ℂ := blk3 1 1 (-Qᴴ) with hRm
  have hRmU : IsUnitaryR Rm := by
    constructor
    · rw [hRm, blk3_conjTranspose, blk3_mul]
      simp [hQ.2, blk3, fromBlocks_one]
    · rw [hRm, blk3_conjTranspose, blk3_mul]
      simp [hQ.1, blk3, fromBlocks_one]
  refine ⟨a, b, k, m, e, C, S, V₁, V₂, W₁, W₂ * Rm, hC, hS, hCS, hV₁, hV₂, hW₁, hW₂.mul hRmU,
    ?_⟩
  have hWb' := hW₁.fromBlocks (hW₂.mul hRmU)
  have hD' : (fromBlocks V₁ 0 0 V₂)ᴴ * fromBlocks U₁₁ U₁₂ U₂₁ U₂₂ *
      fromBlocks W₁ 0 0 (W₂ * Rm) =
        (csdForm (Fin a) (Fin b) (Fin m) (Fin e) C S).map (fun x : ℝ => (x : ℂ)) := by
    have h : fromBlocks W₁ 0 0 (W₂ * Rm) = fromBlocks W₁ 0 0 W₂ *
        fromBlocks (1 : Matrix (Fin b ⊕ Fin k ⊕ Fin m) (Fin b ⊕ Fin k ⊕ Fin m) ℂ) 0 0 Rm := by
      rw [fromBlocks_multiply]
      simp
    rw [h, ← Matrix.mul_assoc, hD, hD₁₁, hD₁₂, hD₂₁, hP, fromBlocks_multiply,
      csdForm_map, hRm, blk3_mul, blk3_mul]
    simp [hQ.2]
  calc fromBlocks U₁₁ U₁₂ U₂₁ U₂₂
      = (fromBlocks V₁ 0 0 V₂ * (fromBlocks V₁ 0 0 V₂)ᴴ) * fromBlocks U₁₁ U₁₂ U₂₁ U₂₂ *
          (fromBlocks W₁ 0 0 (W₂ * Rm) * (fromBlocks W₁ 0 0 (W₂ * Rm))ᴴ) := by
        rw [hVb.2, hWb'.2, Matrix.one_mul, Matrix.mul_one]
    _ = fromBlocks V₁ 0 0 V₂ * ((fromBlocks V₁ 0 0 V₂)ᴴ * fromBlocks U₁₁ U₁₂ U₂₁ U₂₂ *
          fromBlocks W₁ 0 0 (W₂ * Rm)) * (fromBlocks W₁ 0 0 (W₂ * Rm))ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hD']

/-- **TT23 Theorem 1 over any finite index types.** Every unitary `U` on
`(R₁ ⊕ R₂) × (C₁ ⊕ C₂)` is `diag(V₁, V₂) · D · diag(W₁, W₂)†` with `D` of the form of Eq. (1),
`V_i`, `W_j` unitary between `R_i`, `C_j` and the parts of Eq. (1). -/
theorem csd_general (U : Matrix (R₁ ⊕ R₂) (C₁ ⊕ C₂) ℂ) (hU : IsUnitaryR U) :
    ∃ (a b k m e : ℕ) (C S : Fin k → ℝ) (V₁ : Matrix R₁ (Fin a ⊕ Fin k ⊕ Fin m) ℂ)
      (V₂ : Matrix R₂ (Fin b ⊕ Fin k ⊕ Fin e) ℂ) (W₁ : Matrix C₁ (Fin b ⊕ Fin k ⊕ Fin m) ℂ)
      (W₂ : Matrix C₂ (Fin a ⊕ Fin k ⊕ Fin e) ℂ),
      (∀ j, 0 < C j ∧ C j < 1) ∧ (∀ j, 0 < S j ∧ S j < 1) ∧ (∀ j, C j ^ 2 + S j ^ 2 = 1) ∧
      IsUnitaryR V₁ ∧ IsUnitaryR V₂ ∧ IsUnitaryR W₁ ∧ IsUnitaryR W₂ ∧
      U = fromBlocks V₁ 0 0 V₂ *
        (csdForm (Fin a) (Fin b) (Fin m) (Fin e) C S).map (fun x : ℝ => (x : ℂ)) *
        (fromBlocks W₁ 0 0 W₂)ᴴ := by
  have h := csd_blocks U.toBlocks₁₁ U.toBlocks₁₂ U.toBlocks₂₁ U.toBlocks₂₂
    (by rwa [fromBlocks_toBlocks])
  rwa [fromBlocks_toBlocks] at h

end

end QAlgLib.CSD
