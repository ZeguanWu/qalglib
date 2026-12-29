import QAlgLib.LIUSELECT.Regs

/-!
# LIUSELECT, part 2: the norm of a block-sparse matrix (proof)

Liu26 p. 18, proof of Eq. (15): "`E` ... has at most `m₀ ≤ m` nonzero blocks in each block row as
well as in each block column. For a Hermitian block matrix, the operator norm is bounded by the
largest sum of block norms in a row." `norm_le_of_blocks`: if every block of `E` has norm at most
`ε` and every block row and every block column has at most `m` nonzero blocks, then `‖E‖ ≤ m ε`.
The proof bounds `‖E v‖` block by block (the triangle inequality, Cauchy–Schwarz over the at most
`m` nonzero blocks of a row, then the column count), where the paper bounds `|⟨v, E v⟩|` with
`2‖v_I‖‖v_J‖ ≤ ‖v_I‖² + ‖v_J‖²`; both are local steps of the same claim.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {β τ : ℕ}

/-- The block of a vector at the block label `J`. -/
def vblk (v : State (β + τ)) (J : Qubits β) : State τ :=
  WithLp.toLp 2 fun j => v (Fin.append J j)

lemma vblk_apply (v : State (β + τ)) (J : Qubits β) (j : Qubits τ) :
    vblk v J j = v (Fin.append J j) :=
  rfl

/-- Sums over data labels as sums over block labels and positions. -/
lemma sum_data {M : Type*} [AddCommMonoid M] (F : Qubits (β + τ) → M) :
    ∑ X, F X = ∑ J, ∑ j, F (Fin.append J j) := by
  let e : Qubits β × Qubits τ ≃ Qubits (β + τ) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun X => (hiB X, loT X)
      left_inv := fun p => by simp
      right_inv := fun X => append_hiB_loT X }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

lemma norm_sq_eq_sum_vblk (v : State (β + τ)) : ‖v‖ ^ 2 = ∑ J, ‖vblk v J‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, sum_data]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma vblk_act (E : Op (β + τ)) (v : State (β + τ)) (I : Qubits β) :
    vblk (act E v) I = ∑ J, act (blk E I J) (vblk v J) := by
  ext i
  rw [vblk_apply, act_apply, sum_data, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [act_apply]
  rfl

lemma norm_act_le_op {k : ℕ} (A : Op k) (v : State k) : ‖act A v‖ ≤ ‖A‖ * ‖v‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM A]
  exact ContinuousLinearMap.le_opNorm _ _

/-- **A block-sparse matrix**: blocks of norm at most `ε`, at most `m` nonzero blocks in every
block row and every block column, so `‖E‖ ≤ m ε`. -/
theorem norm_le_of_blocks (E : Op (β + τ)) {ε m : ℝ} (hε : 0 ≤ ε) (hm : 0 ≤ m)
    (hb : ∀ I J, ‖blk E I J‖ ≤ ε)
    (hrow : ∀ I, ((Finset.univ.filter fun J => blk E I J ≠ 0).card : ℝ) ≤ m)
    (hcol : ∀ J, ((Finset.univ.filter fun I => blk E I J ≠ 0).card : ℝ) ≤ m) :
    ‖E‖ ≤ m * ε := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM E]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hm hε) fun v => ?_
  change ‖act E v‖ ≤ m * ε * ‖v‖
  set a : Qubits β → ℝ := fun J => ‖vblk v J‖ with ha
  set S : Qubits β → Finset (Qubits β) := fun I => Finset.univ.filter fun J => blk E I J ≠ 0
    with hS
  have h1 : ∀ I, ‖vblk (act E v) I‖ ≤ ε * ∑ J ∈ S I, a J := by
    intro I
    rw [vblk_act]
    calc ‖∑ J, act (blk E I J) (vblk v J)‖ ≤ ∑ J, ‖act (blk E I J) (vblk v J)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ J, ‖blk E I J‖ * a J := Finset.sum_le_sum fun J _ => norm_act_le_op _ _
      _ = ∑ J ∈ S I, ‖blk E I J‖ * a J := by
          rw [hS, Finset.sum_filter]
          refine Finset.sum_congr rfl fun J _ => ?_
          by_cases h : blk E I J = 0
          · simp [h]
          · rw [ite_eq_left h]
      _ ≤ ∑ J ∈ S I, ε * a J :=
          Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_right (hb I J) (norm_nonneg _)
      _ = ε * ∑ J ∈ S I, a J := (Finset.mul_sum _ _ _).symm
  have h2 : ∀ I, ‖vblk (act E v) I‖ ^ 2 ≤ ε ^ 2 * m * ∑ J ∈ S I, a J ^ 2 := by
    intro I
    have hs := sq_sum_le_card_mul_sum_sq (s := S I) (f := a)
    have hsum : 0 ≤ ∑ J ∈ S I, a J ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hc : ((S I).card : ℝ) ≤ m := hrow I
    calc ‖vblk (act E v) I‖ ^ 2 ≤ (ε * ∑ J ∈ S I, a J) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (h1 I) 2
      _ = ε ^ 2 * (∑ J ∈ S I, a J) ^ 2 := by ring
      _ ≤ ε ^ 2 * (((S I).card : ℝ) * ∑ J ∈ S I, a J ^ 2) :=
          mul_le_mul_of_nonneg_left hs (sq_nonneg ε)
      _ ≤ ε ^ 2 * (m * ∑ J ∈ S I, a J ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hsum) (sq_nonneg ε)
      _ = ε ^ 2 * m * ∑ J ∈ S I, a J ^ 2 := by ring
  have h3 : ∑ I, ∑ J ∈ S I, a J ^ 2 =
      ∑ J, ((Finset.univ.filter fun I => blk E I J ≠ 0).card : ℝ) * a J ^ 2 := by
    simp only [hS, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h4 : ∑ J, ((Finset.univ.filter fun I => blk E I J ≠ 0).card : ℝ) * a J ^ 2 ≤
      m * ∑ J, a J ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_right (hcol J) (sq_nonneg _)
  have hv : ‖v‖ ^ 2 = ∑ J, a J ^ 2 := norm_sq_eq_sum_vblk v
  have key : ‖act E v‖ ^ 2 ≤ (m * ε * ‖v‖) ^ 2 := by
    rw [norm_sq_eq_sum_vblk (act E v)]
    calc ∑ I, ‖vblk (act E v) I‖ ^ 2 ≤ ∑ I, ε ^ 2 * m * ∑ J ∈ S I, a J ^ 2 :=
          Finset.sum_le_sum fun I _ => h2 I
      _ = ε ^ 2 * m * ∑ I, ∑ J ∈ S I, a J ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ε ^ 2 * m * (m * ∑ J, a J ^ 2) := by
          rw [h3]
          exact mul_le_mul_of_nonneg_left h4 (mul_nonneg (sq_nonneg ε) hm)
      _ = (m * ε * ‖v‖) ^ 2 := by
          rw [mul_pow, hv]
          ring
  have hx := norm_nonneg (act E v)
  have hy : 0 ≤ m * ε * ‖v‖ := mul_nonneg (mul_nonneg hm hε) (norm_nonneg v)
  nlinarith

end

end QAlgLib.LIUSELECT
