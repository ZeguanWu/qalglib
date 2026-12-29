import QAlgLib.CSD.Blocks

/-!
# CSD: the block `D₂₂` (TT23's sketch, issue USYN-3)

TT23 (arXiv:2302.14324v2, p. 5): "For brevity we will only sketch the rest of the argument about
the bottom-right block `D₂₂`. First, `?₁₁ = −C` follows from unitarity of the following block of
`D`, which shows `CS + S?₁₁ = 0` […]. The blocks `?₂₁` and `?₁₂` must then be zero using
unitarity, considering the fifth (block) row and column in `D`. Finally, `?₂₂` is unitary and can
be rotated to the (negative) identity by changing `W₂`."

`d22_form` proves the first three sentences in full: if
`D = (diag(0, C, I) diag(I, S, 0); diag(I, S, 0) P)` is unitary and `S` has no zero entry, then
`P = diag(0, −C, Q)` with `Q` unitary. Entry by entry, from `D†D = I` and `DD† = I`:
* the rows of `P` beside the `I` block of `D₂₁` vanish (that row of `D` already has norm one),
  `fA`; likewise its columns under the `I` block of `D₁₂`, `fC`;
* `C_j S_j δ + S_j P_{(k,j),y} = 0`, so the `k × k` block is `−C` and the rest of those rows is
  `0` (`fB₁`, `fB₂`, `fB₃`; TT23's `CS + S?₁₁ = 0`, then `?₁₂ = 0`), and likewise for the columns
  (`fD`; TT23's `?₂₁ = 0`);
* `Q†Q = I` from the last diagonal block of `D†D = I`.
The rotation of `W₂` is in `QAlgLib.CSD.General`.
-/

namespace QAlgLib.CSD

open Matrix

noncomputable section

variable {A B K M E : Type*} [Fintype A] [Fintype B] [Fintype K] [Fintype M] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq K] [DecidableEq M] [DecidableEq E]

/-- **TT23's sketch for `D₂₂`, proved.** If `D` has the blocks `D₁₁ = diag(0, C, I)`,
`D₁₂ = D₂₁ = diag(I, S, 0)` and an unknown `P = D₂₂`, `D` is unitary and `S_j ≠ 0`, then
`P = diag(0, −C, Q)` with `Q` (TT23's `?₂₂`) unitary. -/
theorem d22_form (C S : K → ℝ) (hS : ∀ j, S j ≠ 0) (P : Matrix (B ⊕ K ⊕ E) (A ⊕ K ⊕ E) ℂ)
    (hD : IsUnitaryR (fromBlocks
      (blk3 (0 : Matrix A B ℂ) (diagonal fun j => (C j : ℂ)) (1 : Matrix M M ℂ))
      (blk3 (1 : Matrix A A ℂ) (diagonal fun j => (S j : ℂ)) (0 : Matrix M E ℂ))
      (blk3 (1 : Matrix B B ℂ) (diagonal fun j => (S j : ℂ)) (0 : Matrix E M ℂ)) P)) :
    P = blk3 0 (-diagonal fun j => (C j : ℂ))
        (Matrix.of fun e₁ e₂ => P (Sum.inr (Sum.inr e₁)) (Sum.inr (Sum.inr e₂))) ∧
      IsUnitaryR (Matrix.of fun e₁ e₂ => P (Sum.inr (Sum.inr e₁)) (Sum.inr (Sum.inr e₂))) := by
  obtain ⟨h₁, h₂⟩ := hD
  have hS' : ∀ j, (S j : ℂ) ≠ 0 := fun j => by exact_mod_cast hS j
  -- the rows of `P` beside the `I` block of `D₂₁`
  have fA : ∀ i y, P (Sum.inl i) y = 0 := by
    intro i y
    have h := congrFun (congrFun h₁ (Sum.inl (Sum.inl i))) (Sum.inr y)
    simpa [blk3, mul_apply, Fintype.sum_sum_type, one_apply, diagonal_apply] using h
  -- the rows of `P` beside `S` in `D₂₁`: `CS + S?₁₁ = 0`
  have fB₁ : ∀ j i, P (Sum.inr (Sum.inl j)) (Sum.inl i) = 0 := by
    intro j i
    have h := congrFun (congrFun h₁ (Sum.inl (Sum.inr (Sum.inl j)))) (Sum.inr (Sum.inl i))
    simpa [blk3, mul_apply, Fintype.sum_sum_type, one_apply, diagonal_apply, hS', apply_ite (starRingEnd ℂ), ite_mul] using h
  have fB₂ : ∀ j j', P (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j')) =
      (-diagonal fun j => (C j : ℂ)) j j' := by
    intro j j'
    have h := congrFun (congrFun h₁ (Sum.inl (Sum.inr (Sum.inl j)))) (Sum.inr (Sum.inr (Sum.inl j')))
    simp [blk3, mul_apply, Fintype.sum_sum_type, one_apply, diagonal_apply,
      apply_ite (starRingEnd ℂ), ite_mul] at h
    rw [Matrix.neg_apply, diagonal_apply]
    split_ifs with hj
    · subst hj
      simp at h
      apply mul_left_cancel₀ (hS' j)
      linear_combination h
    · simp only [Ne.symm hj, if_false, zero_add, mul_eq_zero, hS', false_or] at h
      rw [h, neg_zero]
  have fB₃ : ∀ j e, P (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr e)) = 0 := by
    intro j e
    have h := congrFun (congrFun h₁ (Sum.inl (Sum.inr (Sum.inl j)))) (Sum.inr (Sum.inr (Sum.inr e)))
    simpa [blk3, mul_apply, Fintype.sum_sum_type, one_apply, diagonal_apply, hS', apply_ite (starRingEnd ℂ), ite_mul] using h
  -- the columns of `P` under the `I` block of `D₁₂`
  have fC : ∀ z i, P z (Sum.inl i) = 0 := by
    intro z i
    have h := congrFun (congrFun h₂ (Sum.inl (Sum.inl i))) (Sum.inr z)
    simpa [blk3, mul_apply, Fintype.sum_sum_type, one_apply, diagonal_apply] using h
  -- the columns of `P` under `S` in `D₁₂`, in the last row block
  have fD : ∀ e j, P (Sum.inr (Sum.inr e)) (Sum.inr (Sum.inl j)) = 0 := by
    intro e j
    have h := congrFun (congrFun h₂ (Sum.inl (Sum.inr (Sum.inl j)))) (Sum.inr (Sum.inr (Sum.inr e)))
    simpa [blk3, mul_apply, Fintype.sum_sum_type, one_apply, diagonal_apply, hS', apply_ite (starRingEnd ℂ), ite_mul] using h
  set Q : Matrix E E ℂ := Matrix.of fun e₁ e₂ => P (Sum.inr (Sum.inr e₁)) (Sum.inr (Sum.inr e₂))
    with hQ
  have hP : P = blk3 0 (-diagonal fun j => (C j : ℂ)) Q := by
    ext (i|j|e) (i'|j'|e')
    · simp [blk3, fA]
    · simp [blk3, fA]
    · simp [blk3, fA]
    · simp [blk3, fB₁]
    · simp only [blk3, fromBlocks_apply₂₂, fromBlocks_apply₁₁, fB₂]
    · simp [blk3, fB₃]
    · simp [blk3, fC]
    · simp [blk3, fD]
    · simp [blk3, Q]
  have hQQ : Qᴴ * Q = 1 := by
    ext e₁ e₂
    have h := congrFun (congrFun h₁ (Sum.inr (Sum.inr (Sum.inr e₁)))) (Sum.inr (Sum.inr (Sum.inr e₂)))
    simpa [blk3, Q, mul_apply, Fintype.sum_sum_type, one_apply, fA, fB₃] using h
  exact ⟨hP, hQQ, mul_eq_one_comm.mp hQQ⟩

end

end QAlgLib.CSD
