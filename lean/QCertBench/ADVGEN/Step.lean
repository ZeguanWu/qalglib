import QCertBench.ADVGEN.Pairing

/-!
# ADVGEN: one query changes the progress function little

`HLS07` §3, item 2: `W^t - W^{t+1} ≤ 2 max_i ‖Γ ∘ D_i‖`, for any `blockQuery` of `ADVPOS`.

The source works with the block-diagonal matrices `G`, `D` on `H_I ⊗ H_Q` and the trace norm. The same
computation in the vectors of the pairing:

1. Split `⟨u_x|u_y⟩` into its parts at the positions `i` (`inner_eq_sum_pos`).
2. If `x_i = y_i`, the part at `i` does not change under the query (`ADVPOS.ov_query_eq`). This is the
   source's `ρ - OρO^* = (ρ - OρO^*) ∘ D`, and it is why `Γ` may be replaced by `Γ ∘ D_i` at position `i`.
3. `norm_pairing_self_le` for `Γ ∘ D_i`, for the state before and after the query (the source's
   "triangle inequality" and "`O` is unitary").
4. The weights at the positions sum to `∑_x |δ_x|² = 1` (the source's `‖ρ‖_tr = 1`).

This covers the source's diagonal phase query and also the register query, since both act on `|i, p, z⟩`
by a unitary on `p` that depends only on `x_i`.
-/

namespace QCertBench.ADVGEN

open Matrix Finset QCertBench.HELSTROM QCertBench.ADVPOS
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

noncomputable section

/-! ## The part of a vector at one position -/

section Pos

variable {P A Z : Type*} [Fintype P] [Fintype A] [Fintype Z]

/-- The part of `ψ` at position `i`, as a vector on `A × Z`. -/
def pos (ψ : EuclideanSpace ℂ (P × A × Z)) (i : P) : EuclideanSpace ℂ (A × Z) :=
  WithLp.toLp 2 fun w => ψ (i, w.1, w.2)

omit [Fintype P] in
lemma inner_pos (ψ φ : EuclideanSpace ℂ (P × A × Z)) (i : P) :
    ⟪pos ψ i, pos φ i⟫_ℂ = ov ψ φ i := by
  simp only [ov, ADVPOS.slice, pos, PiLp.inner_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma inner_eq_sum_pos (ψ φ : EuclideanSpace ℂ (P × A × Z)) :
    ⟪ψ, φ⟫_ℂ = ∑ i, ⟪pos ψ i, pos φ i⟫_ℂ := by
  simp only [inner_pos]
  exact inner_eq_sum_ov ψ φ

lemma sum_norm_sq_pos (ψ : EuclideanSpace ℂ (P × A × Z)) :
    ∑ i, ‖pos ψ i‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, pos]

omit [Fintype P] [Fintype A] [Fintype Z] in
lemma pos_smul (c : ℂ) (ψ : EuclideanSpace ℂ (P × A × Z)) (i : P) :
    pos (c • ψ) i = c • pos ψ i := by
  ext w
  simp [pos]

end Pos

/-! ## One query -/

section Step

variable {P A Z L : Type*} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
  [Fintype Z] [DecidableEq Z] [DecidableEq L]

/-- The core of **`HLS07` item 2**: for unit states `ψ_x`, a block query changes the pairing of the
vectors `δ_x ψ_x` by at most `2 max_i ‖Γ ∘ D_i‖`. -/
theorem pairing_query_le {V : L → Matrix A A ℂ} (hV : ∀ c, V c ∈ Matrix.unitaryGroup A ℂ)
    (hO : ∀ x : P → L, blockQuery Z V x ∈ Matrix.unitaryGroup (P × A × Z) ℂ)
    {S : Finset (P → L)} (Γ : Matrix S S ℂ) {δ : S → ℂ} (hδ : ∑ x, ‖δ x‖ ^ 2 = 1)
    (ψ : S → EuclideanSpace ℂ (P × A × Z)) (hψ : ∀ x, ‖ψ x‖ = 1) :
    ‖pairing Γ (fun x => δ x • ψ x) (fun x => δ x • ψ x) -
        pairing Γ (fun x => δ x • opAct (blockQuery Z V x.1) (ψ x))
          (fun x => δ x • opAct (blockQuery Z V x.1) (ψ x))‖ ≤ 2 * maskedMax Γ := by
  set u : S → EuclideanSpace ℂ (P × A × Z) := fun x => δ x • ψ x with hu
  set u' : S → EuclideanSpace ℂ (P × A × Z) := fun x => δ x • opAct (blockQuery Z V x.1) (ψ x)
    with hu'
  -- The source's `ρ - OρO^* = (ρ - OρO^*) ∘ D`.
  have hmask : ∀ (x y : S) (i : P),
      diffMask S i x y * (⟪pos (u x) i, pos (u y) i⟫_ℂ - ⟪pos (u' x) i, pos (u' y) i⟫_ℂ) =
        ⟪pos (u x) i, pos (u y) i⟫_ℂ - ⟪pos (u' x) i, pos (u' y) i⟫_ℂ := by
    intro x y i
    by_cases h : x.1 i = y.1 i
    · have hq := ov_query_eq (Z := Z) hV h (ψ x) (ψ y)
      simp only [hu, hu', pos_smul, inner_smul_left, inner_smul_right, inner_pos, hq]
      ring
    · simp [diffMask, h]
  have hsplit : pairing Γ u u - pairing Γ u' u' =
      ∑ i, (pairing (Γ ⊙ diffMask S i) (fun x => pos (u x) i) (fun x => pos (u x) i) -
        pairing (Γ ⊙ diffMask S i) (fun x => pos (u' x) i) (fun x => pos (u' x) i)) := by
    have hterm : ∀ x y, Γ x y * ⟪u x, u y⟫_ℂ - Γ x y * ⟪u' x, u' y⟫_ℂ =
        ∑ i, ((Γ ⊙ diffMask S i) x y * ⟪pos (u x) i, pos (u y) i⟫_ℂ -
          (Γ ⊙ diffMask S i) x y * ⟪pos (u' x) i, pos (u' y) i⟫_ℂ) := by
      intro x y
      rw [inner_eq_sum_pos (u x), inner_eq_sum_pos (u' x), ← mul_sub, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.hadamard_apply, ← mul_sub, mul_assoc, hmask]
    calc pairing Γ u u - pairing Γ u' u'
        = ∑ x, ∑ y, (Γ x y * ⟪u x, u y⟫_ℂ - Γ x y * ⟪u' x, u' y⟫_ℂ) := by
          simp only [pairing, Finset.sum_sub_distrib]
      _ = ∑ x, ∑ y, ∑ i, ((Γ ⊙ diffMask S i) x y * ⟪pos (u x) i, pos (u y) i⟫_ℂ -
          (Γ ⊙ diffMask S i) x y * ⟪pos (u' x) i, pos (u' y) i⟫_ℂ) := by
          simp only [hterm]
      _ = ∑ i, ∑ x, ∑ y, ((Γ ⊙ diffMask S i) x y * ⟪pos (u x) i, pos (u y) i⟫_ℂ -
          (Γ ⊙ diffMask S i) x y * ⟪pos (u' x) i, pos (u' y) i⟫_ℂ) := by
          calc _ = ∑ x, ∑ i, ∑ y, ((Γ ⊙ diffMask S i) x y * ⟪pos (u x) i, pos (u y) i⟫_ℂ -
                (Γ ⊙ diffMask S i) x y * ⟪pos (u' x) i, pos (u' y) i⟫_ℂ) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
      _ = _ := by
          simp only [pairing, Finset.sum_sub_distrib]
  have hnormu : ∑ x, ‖u x‖ ^ 2 = 1 := by
    rw [← hδ]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [hu, norm_smul, hψ]
  have hnormu' : ∑ x, ‖u' x‖ ^ 2 = 1 := by
    rw [← hδ]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [hu', norm_smul, norm_opAct (hO _), hψ]
  have hsum : ∀ w : S → EuclideanSpace ℂ (P × A × Z),
      ∑ i, ∑ x, ‖pos (w x) i‖ ^ 2 = ∑ x, ‖w x‖ ^ 2 := by
    intro w
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => sum_norm_sq_pos (w x)
  have hmax : 0 ≤ maskedMax Γ := Real.iSup_nonneg fun _ => norm_nonneg _
  rw [hsplit]
  calc ‖∑ i, (pairing (Γ ⊙ diffMask S i) (fun x => pos (u x) i) (fun x => pos (u x) i) -
        pairing (Γ ⊙ diffMask S i) (fun x => pos (u' x) i) (fun x => pos (u' x) i))‖
      ≤ ∑ i, (maskedMax Γ * ∑ x, ‖pos (u x) i‖ ^ 2 + maskedMax Γ * ∑ x, ‖pos (u' x) i‖ ^ 2) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sub_le _ _).trans ?_)
        have hi : ‖Γ ⊙ diffMask S i‖ ≤ maskedMax Γ :=
          le_ciSup (f := fun i => ‖Γ ⊙ diffMask S i‖) (Set.finite_range _).bddAbove i
        refine add_le_add ((norm_pairing_self_le _ _).trans ?_) ((norm_pairing_self_le _ _).trans ?_)
        · exact mul_le_mul_of_nonneg_right hi (Finset.sum_nonneg fun _ _ => by positivity)
        · exact mul_le_mul_of_nonneg_right hi (Finset.sum_nonneg fun _ _ => by positivity)
    _ = 2 * maskedMax Γ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hsum, hnormu, hnormu']
        ring

/-- **`HLS07` §3, item 2**, for any block query with unitary blocks. -/
theorem progress_step_block {V : L → Matrix A A ℂ} (hV : ∀ c, V c ∈ Matrix.unitaryGroup A ℂ)
    (hO : ∀ x : P → L, blockQuery Z V x ∈ Matrix.unitaryGroup (P × A × Z) ℂ)
    {S : Finset (P → L)} (B : Algorithm (P × A × Z)) (Γ : Matrix S S ℂ) {δ : S → ℂ}
    (hδ : ∑ x, ‖δ x‖ ^ 2 = 1) {t : ℕ} (ht : t < B.queries) :
    progress B (fun x : S => blockQuery Z V x.1) Γ δ t -
        progress B (fun x : S => blockQuery Z V x.1) Γ δ (t + 1) ≤ 2 * maskedMax Γ := by
  obtain ⟨U, hU⟩ := B.stateAfter_succ ht
  set ψ : S → EuclideanSpace ℂ (P × A × Z) := fun x => B.stateAfter (blockQuery Z V x.1) t
  have hnext : pairing Γ (scaled B (fun x : S => blockQuery Z V x.1) δ (t + 1))
      (scaled B (fun x : S => blockQuery Z V x.1) δ (t + 1)) =
      pairing Γ (fun x => δ x • opAct (blockQuery Z V x.1) (ψ x))
        (fun x => δ x • opAct (blockQuery Z V x.1) (ψ x)) := by
    simp only [pairing, scaled, hU, inner_smul_left, inner_smul_right, inner_opAct U.2, ψ]
  have hkey := pairing_query_le (Z := Z) hV hO Γ hδ ψ (fun x => B.norm_stateAfter (hO _) t)
  rw [progress_eq, progress_eq, hnext, ← Complex.sub_re]
  exact (Complex.re_le_norm _).trans hkey

end Step

/-! ## The source's queries are block queries -/

section Queries

variable {P : Type*} (Z : Type*) [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] {q : ℕ}

/-- The block of the source's phase query. -/
def rootBlock (c : Fin q) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.diagonal fun p => Complex.exp (2 * Real.pi * Complex.I / q * ((p : ℕ) * (c : ℕ)))

/-- A diagonal matrix with entries of modulus one is unitary. -/
lemma diagonal_mem_unitaryGroup {W : Type*} [Fintype W] [DecidableEq W] {d : W → ℂ}
    (hd : ∀ w, ‖d w‖ = 1) : Matrix.diagonal d ∈ Matrix.unitaryGroup W ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext w
  simp only [Pi.star_apply, Complex.star_def]
  rw [Complex.conj_mul', hd]
  simp

lemma norm_rootPhase (a : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / q * a)‖ = 1 := by
  have h : (2 * (Real.pi : ℂ) * Complex.I / q * a) = ((2 * Real.pi / q * a : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma rootBlock_mem_unitaryGroup (c : Fin q) : rootBlock c ∈ Matrix.unitaryGroup (Fin q) ℂ :=
  diagonal_mem_unitaryGroup fun p => by
    have h := norm_rootPhase (q := q) (((p : ℕ) * (c : ℕ) : ℕ) : ℝ)
    simpa using h

lemma rootPhaseQuery_mem_unitaryGroup (x : P → Fin q) :
    rootPhaseQuery Z x ∈ Matrix.unitaryGroup (P × Fin q × Z) ℂ :=
  diagonal_mem_unitaryGroup fun w => by
    have h := norm_rootPhase (q := q) (((w.2.1 : ℕ) * (x w.1 : ℕ) : ℕ) : ℝ)
    simpa using h

omit [Fintype P] [Fintype Z] in
lemma rootPhaseQuery_eq_blockQuery : (rootPhaseQuery Z : (P → Fin q) → _) = blockQuery Z rootBlock := by
  funext x
  ext ⟨i', a', z'⟩ ⟨i, a, z⟩
  simp only [rootPhaseQuery, blockQuery, rootBlock, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hi : i' = i <;> by_cases hz : z' = z <;> by_cases ha : a' = a <;>
    simp [hi, hz, ha]

/-- **`HLS07` §3, item 2**, for both of the source's query forms. -/
theorem progressStep_claim : ProgressStep := by
  intro P Z q _ _ _ _ _ S A Γ δ t _ hδ ht
  constructor
  · have h := progress_step_block (Z := Z) (V := rootBlock) rootBlock_mem_unitaryGroup
      (fun x => by rw [← congrFun (rootPhaseQuery_eq_blockQuery Z) x];
                   exact rootPhaseQuery_mem_unitaryGroup Z x)
      (S := S) A Γ hδ ht
    simpa only [rootPhaseQuery_eq_blockQuery] using h
  · have h := progress_step_block (Z := Z) (V := xorBlock (A := Fin q)) xorBlock_mem_unitaryGroup
      (fun x => by rw [← congrFun (xorQuery_eq_blockQuery Z) x];
                   exact xorQuery_mem_unitaryGroup Z x)
      (S := S) A Γ hδ ht
    simpa only [xorQuery_eq_blockQuery] using h

end Queries

end

end QCertBench.ADVGEN
