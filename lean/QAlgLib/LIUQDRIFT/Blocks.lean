import QAlgLib.LIUQDRIFT.Statement
import QAlgLib.BLOCKFLAT.Main

/-!
# LIUQDRIFT: the block algebra of Lemma 6 (Liu et al., App. B2)

`Liu26` (arXiv:2610.18589v1), proof of Lemma 6 on pp. 15–16. The deterministic facts it uses:

* `isHermitian_piece`, `sum_piece`: every assignment gives Hermitian pieces with `∑_k H_k = H'`
  (p. 7, "each piece is Hermitian and `∑_k H_k = H'`").
* `pairPart H p`, the block pair `p` of `H'` (the matrix `B_p` of the proof):
  `piece_eq_sum` is `H_k = ∑_p 1[a_p = k] B_p`, and `sum_pairPart` is `∑_p B_p = H'`.
* `norm_pairPart_le`: `‖B_p‖ ≤ g`. The proof states it; here it is derived from the block bound
  `‖H'_IJ‖ ≤ g`, since `B_p` has at most one nonzero block in each block row and each block column.
* `sum_pairPart_sq`: `∑_p B_p² = pinch(H'²)`, the block-diagonal part of `H'²`;
  `norm_pinch_le`: `‖pinch M‖ ≤ ‖M‖`. Together they give the variance bound `‖∑_p B_p²‖ ≤ ‖H'‖²` of
  the proof.
* `card_row_le`: a nonzero block `(I, J)` of `H_k` has `a_{IJ} = k`, so the number of nonzero
  blocks in a block row is at most the number of block pairs of that row assigned to `k`;
  `card_col_eq`: since `H_k` is Hermitian, block column `J` has as many nonzero blocks as block row
  `J`.

The two norm bounds use `norm_le_of_blocks`: a matrix whose block row `K` has its only nonzero block
in block column `τ K`, for a permutation `τ` of the block labels, has norm at most the largest of
these blocks (the vector computation `‖Bv‖² = ∑_K ‖B_{K,τK} v_{τK}‖²`).
-/

namespace QAlgLib.LIUQDRIFT

open Matrix Finset QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {r m : ℕ}

lemma label_append (I : Qubits r) (y : Qubits m) : label r m (Fin.append I y) = I := by
  funext i
  simp [label]

/-! ## The pieces of an assignment -/

lemma isHermitian_piece {H : Op (r + m)} (hH : H.IsHermitian) {s : ℕ}
    (a : Sym2 (Qubits r) → Fin s) (k : Fin s) : (piece H a k).IsHermitian := by
  refine IsHermitian.ext fun x y => ?_
  simp only [piece, of_apply]
  rw [Sym2.eq_swap]
  split_ifs
  · exact hH.apply x y
  · exact star_zero _

lemma sum_piece (H : Op (r + m)) {s : ℕ} (a : Sym2 (Qubits r) → Fin s) :
    ∑ k, piece H a k = H := by
  ext x y
  simp [Matrix.sum_apply, piece, Finset.sum_ite_eq]

/-- The block pair `p` of `H'` (`Liu26` p. 15, the matrix `B_p`): the entries of `H'` whose pair of
block labels is `p`. -/
def pairPart (H : Op (r + m)) (p : Sym2 (Qubits r)) : Op (r + m) :=
  Matrix.of fun x y => if s(label r m x, label r m y) = p then H x y else 0

/-- The block-diagonal part of `M`: the entries whose two block labels agree. -/
def pinch (M : Op (r + m)) : Op (r + m) :=
  Matrix.of fun x y => if label r m x = label r m y then M x y else 0

lemma isHermitian_pairPart {H : Op (r + m)} (hH : H.IsHermitian) (p : Sym2 (Qubits r)) :
    (pairPart H p).IsHermitian := by
  refine IsHermitian.ext fun x y => ?_
  simp only [pairPart, of_apply]
  rw [Sym2.eq_swap]
  split_ifs
  · exact hH.apply x y
  · exact star_zero _

/-- `H_k = ∑_p 1[a_p = k] B_p`. -/
lemma piece_eq_sum (H : Op (r + m)) {s : ℕ} (a : Sym2 (Qubits r) → Fin s) (k : Fin s) :
    piece H a k = ∑ p, (if a p = k then (1 : ℝ) else 0) • pairPart H p := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, piece, pairPart, of_apply]
  rw [Finset.sum_eq_single (s(label r m x, label r m y))]
  · by_cases h : a s(label r m x, label r m y) = k <;> simp [h]
  · intro p _ hp
    rw [ite_eq_right (Ne.symm hp), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `∑_p B_p = H'`. -/
lemma sum_pairPart (H : Op (r + m)) : ∑ p, pairPart H p = H := by
  ext x y
  simp [Matrix.sum_apply, pairPart, Finset.sum_ite_eq]

lemma blk_pairPart (H : Op (r + m)) (p : Sym2 (Qubits r)) (I J : Qubits r) :
    blk (pairPart H p) I J = if s(I, J) = p then blk H I J else 0 := by
  ext y y'
  by_cases h : s(I, J) = p <;> simp [blk, pairPart, label_append, h]

/-! ## Norms of block-sparse matrices -/

/-- `∑_y |(Xw)_y|² ≤ ‖X‖² ∑_y |w_y|²`. -/
lemma sum_norm_sq_mulVec_le {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix k k ℂ)
    (w : k → ℂ) : ∑ i, ‖(X *ᵥ w) i‖ ^ 2 ≤ ‖X‖ ^ 2 * ∑ i, ‖w i‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec X (WithLp.toLp 2 w)
  have h2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

/-- A matrix whose block row `K` has its only nonzero block in block column `τ K`, for a
permutation `τ` of the block labels, has norm at most the largest of these blocks. -/
lemma norm_le_of_blocks (B : Op (r + m)) (τ : Qubits r ≃ Qubits r) {g : ℝ} (hg : 0 ≤ g)
    (hz : ∀ K K' (y y' : Qubits m), K' ≠ τ K → B (Fin.append K y) (Fin.append K' y') = 0)
    (hb : ∀ K, ‖blk B K (τ K)‖ ≤ g) : ‖B‖ ≤ g := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hg fun v => ?_
  set w : Qubits (r + m) → ℂ := v.ofLp with hw
  have hT : ‖((toEuclideanLin (𝕜 := ℂ) (m := Qubits (r + m)) (n := Qubits (r + m))).trans
      LinearMap.toContinuousLinearMap B) v‖ ^ 2 = ∑ x, ‖(B *ᵥ w) x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hv : ‖v‖ ^ 2 = ∑ x, ‖w x‖ ^ 2 := EuclideanSpace.norm_sq_eq v
  have hBv : ∀ K y, (B *ᵥ w) (Fin.append K y) =
      (blk B K (τ K) *ᵥ fun y' => w (Fin.append (τ K) y')) y := by
    intro K y
    simp only [mulVec, dotProduct]
    rw [DENSITY.sum_qubits_add, Finset.sum_eq_single (τ K)]
    · rfl
    · intro K' _ hK'
      exact Finset.sum_eq_zero fun y' _ => by rw [hz K K' y y' hK', zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsq : ∑ x, ‖(B *ᵥ w) x‖ ^ 2 ≤ g ^ 2 * ∑ x, ‖w x‖ ^ 2 := by
    rw [DENSITY.sum_qubits_add, DENSITY.sum_qubits_add (fun x => ‖w x‖ ^ 2), Finset.mul_sum]
    calc ∑ K, ∑ y, ‖(B *ᵥ w) (Fin.append K y)‖ ^ 2
        = ∑ K, ∑ y, ‖(blk B K (τ K) *ᵥ fun y' => w (Fin.append (τ K) y')) y‖ ^ 2 := by
          simp only [hBv]
      _ ≤ ∑ K, g ^ 2 * ∑ y, ‖w (Fin.append (τ K) y)‖ ^ 2 := by
          refine Finset.sum_le_sum fun K _ => (sum_norm_sq_mulVec_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb K) 2)
            (Finset.sum_nonneg fun _ _ => by positivity)
      _ = ∑ K, g ^ 2 * ∑ y, ‖w (Fin.append K y)‖ ^ 2 :=
          Equiv.sum_comp τ (fun K => g ^ 2 * ∑ y, ‖w (Fin.append K y)‖ ^ 2)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [hT, mul_pow, hv]
  exact hsq

/-- `‖H'_IJ‖ ≤ ‖H'‖`: a block is `P_I H' P_J†` with `‖P_I‖, ‖P_J†‖ ≤ 1` (`BLOCKFLAT`). -/
lemma norm_blk_le (M : Op (r + m)) (I J : Qubits r) : ‖blk M I J‖ ≤ ‖M‖ := by
  have e : blk M I J = BLOCKFLAT.blockIJ M I J := by
    ext y y'
    rw [BLOCKFLAT.blockIJ_apply]
    rfl
  have hI : ‖BLOCKFLAT.blockSel m I‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose]
    exact BLOCKFLAT.norm_blockSel_conjTranspose_le I
  rw [e, BLOCKFLAT.blockIJ]
  calc ‖BLOCKFLAT.blockSel m I * M * (BLOCKFLAT.blockSel m J)ᴴ‖
      ≤ ‖BLOCKFLAT.blockSel m I * M‖ * ‖(BLOCKFLAT.blockSel m J)ᴴ‖ := l2_opNorm_mul _ _
    _ ≤ (‖BLOCKFLAT.blockSel m I‖ * ‖M‖) * 1 :=
        mul_le_mul (l2_opNorm_mul _ _) (BLOCKFLAT.norm_blockSel_conjTranspose_le J)
          (norm_nonneg _) (by positivity)
    _ ≤ (1 * ‖M‖) * 1 := by gcongr
    _ = ‖M‖ := by ring

/-- **`‖B_p‖ ≤ g`**: the block pair `{I, J}` has its nonzero blocks at `(I, J)` and `(J, I)` only,
one in each block row and each block column. -/
lemma norm_pairPart_le (H : Op (r + m)) {g : ℝ} (hg0 : 0 ≤ g) (hg : ∀ I J, ‖blk H I J‖ ≤ g)
    (p : Sym2 (Qubits r)) : ‖pairPart H p‖ ≤ g := by
  refine Sym2.ind (fun I J => ?_) p
  refine norm_le_of_blocks _ (Equiv.swap I J) hg0 (fun K K' y y' hK => ?_) (fun K => ?_)
  · simp only [pairPart, of_apply, label_append]
    rw [ite_eq_right]
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hK (by rw [h1, h2, Equiv.swap_apply_left])
    · exact hK (by rw [h1, h2, Equiv.swap_apply_right])
  · rw [blk_pairPart]
    split_ifs
    · exact hg _ _
    · rw [norm_zero]
      exact hg0

/-- **`∑_p B_p² = pinch(H'²)`**: `B_p B_p` keeps the products `H'_{x y} H'_{y z}` with
`{x_h, y_h} = {y_h, z_h} = p`, that is, with `x_h = z_h`. -/
lemma sum_pairPart_sq (H : Op (r + m)) : ∑ p, pairPart H p ^ 2 = pinch (H ^ 2) := by
  ext x z
  simp only [Matrix.sum_apply, sq, Matrix.mul_apply, pairPart, pinch, of_apply]
  rw [Finset.sum_comm]
  have hc : ∀ y : Qubits (r + m), s(label r m y, label r m z) = s(label r m x, label r m y) ↔
      label r m x = label r m z := by
    intro y
    rw [Sym2.eq_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨-, h2⟩)
      · exact h1.symm.trans h2.symm
      · exact h2.symm
    · intro h
      exact Or.inr ⟨rfl, h.symm⟩
  have hy : ∀ y, ∑ p, (if s(label r m x, label r m y) = p then H x y else 0) *
      (if s(label r m y, label r m z) = p then H y z else 0) =
      if label r m x = label r m z then H x y * H y z else 0 := by
    intro y
    rw [Finset.sum_eq_single (s(label r m x, label r m y))]
    · rw [ite_eq_left rfl]
      by_cases h : label r m x = label r m z
      · rw [ite_eq_left ((hc y).2 h), ite_eq_left h]
      · rw [ite_eq_right (mt (hc y).1 h), ite_eq_right h, mul_zero]
    · intro p _ hp
      rw [ite_eq_right (Ne.symm hp), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [hy]
  by_cases h : label r m x = label r m z <;> simp [h]

lemma blk_pinch (M : Op (r + m)) (I : Qubits r) : blk (pinch M) I I = blk M I I := by
  ext y y'
  simp [blk, pinch, label_append]

/-- **`‖pinch M‖ ≤ ‖M‖`**: the block-diagonal part has one block in each block row. -/
lemma norm_pinch_le (M : Op (r + m)) : ‖pinch M‖ ≤ ‖M‖ := by
  refine norm_le_of_blocks _ (Equiv.refl _) (norm_nonneg _) (fun K K' y y' hK => ?_) (fun K => ?_)
  · simp only [Equiv.refl_apply] at hK
    simp only [pinch, of_apply, label_append]
    exact ite_eq_right (Ne.symm hK)
  · rw [Equiv.refl_apply, blk_pinch]
    exact norm_blk_le M K K

/-! ## Nonzero blocks of a piece -/

lemma blk_piece_eq_zero (H : Op (r + m)) {s : ℕ} {a : Sym2 (Qubits r) → Fin s} {k : Fin s}
    {I J : Qubits r} (h : a s(I, J) ≠ k) : blk (piece H a k) I J = 0 := by
  ext y y'
  simp [blk, piece, label_append, h]

/-- A nonzero block `(I, J)` of `H_k` has `a_{IJ} = k`. -/
lemma card_row_le (H : Op (r + m)) {s : ℕ} (a : Sym2 (Qubits r) → Fin s) (k : Fin s)
    (I : Qubits r) :
    (Finset.univ.filter fun J => blk (piece H a k) I J ≠ 0).card ≤
      (Finset.univ.filter fun J => a s(I, J) = k).card := by
  refine Finset.card_le_card fun J hJ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
  by_contra h
  exact hJ (blk_piece_eq_zero H h)

lemma blk_swap_of_isHermitian {P : Op (r + m)} (hP : P.IsHermitian) (I J : Qubits r) :
    blk P J I = (blk P I J)ᴴ := by
  ext y y'
  simp only [blk, conjTranspose_apply, of_apply]
  exact (hP.apply _ _).symm

/-- For Hermitian `P`, block column `J` has as many nonzero blocks as block row `J`. -/
lemma card_col_eq {P : Op (r + m)} (hP : P.IsHermitian) (J : Qubits r) :
    (Finset.univ.filter fun I => blk P I J ≠ 0) = Finset.univ.filter fun I => blk P J I ≠ 0 := by
  ext I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [blk_swap_of_isHermitian hP I J]
  simp only [ne_eq, conjTranspose_eq_zero]

end

end QAlgLib.LIUQDRIFT
