import QAlgLib.HALMOSDIL.Basic
import QAlgLib.BLOCKENC.Basic

/-!
# HALMOSDIL: the claims on qubits (proof)

For `b = 2^k`, `halOp C` is `hal C` relabeled by the bijection
`flagEquiv k : Qubits (1 + k) ≃ Qubits k ⊕ Qubits k` (`flagSplit`: the flag on the first wire
names the block, the last `k` wires the label inside it). So, for a contraction `C` on `k` qubits:
* `halOp_mem_unitaryGroup`: `halOp C` is unitary (YZZ26 Eq. (47), `unitarity_claim`);
* `block_halOp`: its block `(⟨0| ⊗ I) Hal(C) (|0⟩ ⊗ I)` (item BLOCKENC's `block`) is `C`;
* `qubitBlockEncoding_claim` (YZZ26 p. 5; Liu26 p. 16) and `scaledBlockEncoding_claim` (Liu26
  p. 8, the dilation of `K/g`): the exact `(1, 1, 0)`- and `(g, 1, 0)`-block encodings;
* `flagZeroAction_claim` (Liu26 p. 16; YZZ26 Eqs. (53)–(55)): the action on `|0⟩ ⊗ ψ`, by
  splitting the sum over the labels by the flag;
* `padding_claim` (Liu26 p. 16): `Hal(0) = [[0, I], [I, 0]] = X ⊗ I`.

`flagEquiv` and the lemmas on `flagSplit` restate `Sanity.lean`'s `flagSplitEquiv`,
`flagSplit_append_zero`, `flagSplit_append_one` and `flagSplit_cases` under other names, so that
the proof does not import the sanity checks.
-/

namespace QAlgLib.HALMOSDIL

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

variable {k : ℕ}

/-! ## The flag -/

lemma flagSplit_zero_append (y : Qubits k) :
    flagSplit (Fin.append (![0] : Qubits 1) y) = Sum.inl y := by
  simp [flagSplit]

lemma flagSplit_one_append (y : Qubits k) :
    flagSplit (Fin.append (![1] : Qubits 1) y) = Sum.inr y := by
  simp [flagSplit]

/-- The flag `0` of item BLOCKENC's `|0^a⟩` (`a = 1`) names the first block. -/
lemma flagSplit_zeroAnc_append (y : Qubits k) :
    flagSplit (Fin.append (0 : Qubits 1) y) = Sum.inl y := by
  simp [flagSplit]

/-- Every label of `1 + k` qubits is `|0⟩|y⟩` or `|1⟩|y⟩`, `y` its last `k` wires. -/
lemma eq_append_flag (z : Qubits (1 + k)) :
    z = Fin.append ![0] (fun j => z (Fin.natAdd 1 j)) ∨
      z = Fin.append ![1] (fun j => z (Fin.natAdd 1 j)) := by
  rcases Fin.exists_fin_two.mp ⟨z (Fin.castAdd k 0), rfl⟩ with h | h
  · left
    rw [eq_append_iff]
    refine ⟨funext fun i => ?_, rfl⟩
    fin_cases i
    simpa using h
  · right
    rw [eq_append_iff]
    refine ⟨funext fun i => ?_, rfl⟩
    fin_cases i
    simpa using h

/-- `flagSplit` as a bijection `Qubits (1 + k) ≃ Qubits k ⊕ Qubits k`, with inverse
`inl y ↦ |0⟩|y⟩`, `inr y ↦ |1⟩|y⟩`. -/
def flagEquiv (k : ℕ) : Qubits (1 + k) ≃ Qubits k ⊕ Qubits k where
  toFun := flagSplit
  invFun := Sum.elim (Fin.append ![0]) (Fin.append ![1])
  left_inv z := by
    rcases eq_append_flag z with h | h
    · rw [h, flagSplit_zero_append, Sum.elim_inl]
    · rw [h, flagSplit_one_append, Sum.elim_inr]
  right_inv := by
    rintro (y | y)
    · exact flagSplit_zero_append y
    · exact flagSplit_one_append y

lemma flagEquiv_symm_inl (y : Qubits k) : (flagEquiv k).symm (Sum.inl y) = Fin.append ![0] y :=
  rfl

lemma flagEquiv_symm_inr (y : Qubits k) : (flagEquiv k).symm (Sum.inr y) = Fin.append ![1] y :=
  rfl

/-- `halOp C` is `hal C` relabeled by `flagEquiv`. -/
lemma halOp_eq_submatrix (C : Op k) : halOp C = (hal C).submatrix (flagEquiv k) (flagEquiv k) :=
  rfl

/-- The entry of `halOp C` at the labels of `s` and `t` is the entry of `hal C` at `s, t`. -/
lemma halOp_apply (C : Op k) (s t : Qubits k ⊕ Qubits k) :
    halOp C ((flagEquiv k).symm s) ((flagEquiv k).symm t) = hal C s t := by
  rw [halOp_eq_submatrix, submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A sum over the labels of `1 + k` qubits, as a sum over the two blocks. -/
lemma sum_flagEquiv {M : Type*} [AddCommMonoid M] (f : Qubits (1 + k) → M) :
    ∑ z, f z = ∑ s : Qubits k ⊕ Qubits k, f ((flagEquiv k).symm s) :=
  ((flagEquiv k).symm.sum_comp f).symm

/-! ## States on the flag and the data register -/

/-- `u ⊗ v` at the label `x y` is `u_x v_y`. -/
lemma tensor_at_append {m n : ℕ} (u : State m) (v : State n) (x : Qubits m) (y : Qubits n) :
    tensor u v (Fin.append x y) = u x * v y := by
  rw [tensor_apply]
  simp only [Fin.append_left, Fin.append_right]

lemma flagOne_ne_flagZero : (![1] : Qubits 1) ≠ ![0] := by
  intro h
  have h0 := congrFun h 0
  simp at h0

lemma ket_apply_self {n : ℕ} (x : Qubits n) : ket x x = 1 := by
  rw [ket_apply, ite_eq_left rfl]

lemma ket_flag_zero_one : ket (![0] : Qubits 1) ![1] = 0 := by
  rw [ket_apply, ite_eq_right flagOne_ne_flagZero]

lemma ket_flag_one_zero : ket (![1] : Qubits 1) ![0] = 0 := by
  rw [ket_apply, ite_eq_right flagOne_ne_flagZero.symm]

/-! ## Unitarity and the block -/

/-- `halOp C` is unitary for a contraction `C`: `hal C` is (YZZ26 Eq. (47)), and a relabeling
by a bijection keeps it. -/
lemma halOp_mem_unitaryGroup {C : Op k} (hC : ‖C‖ ≤ 1) :
    halOp C ∈ unitaryGroup (Qubits (1 + k)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, halOp_eq_submatrix, conjTranspose_submatrix,
    submatrix_mul_equiv, (unitarity_claim (Qubits k) C hC).1, submatrix_one_equiv]

/-- The block `(⟨0| ⊗ I) Hal(C) (|0⟩ ⊗ I)` of `halOp C` (item BLOCKENC's `block`, the flag the
ancilla) is `C`: YZZ26 Eq. (44) on qubits. -/
lemma block_halOp (C : Op k) : BLOCKENC.block (halOp C) = C := by
  ext x y
  rw [BLOCKENC.block_apply, halOp, submatrix_apply, flagSplit_zeroAnc_append,
    flagSplit_zeroAnc_append, hal, fromBlocks_apply₁₁]

/-! ## The claims on qubits -/

/-- **YZZ26 p. 5** ("`Hal(C)` is a block encoding of `C`, i.e., (44)") and **Liu26 p. 16** (the
dilation "is a unitary on `F, T`"): for a contraction `C` on `k` qubits, `halOp C` is unitary, its
block is `C`, and it is an exact `(1, 1, 0)`-block encoding of `C`. -/
theorem qubitBlockEncoding_claim : QubitBlockEncoding := by
  intro k C hC
  have hU := halOp_mem_unitaryGroup hC
  refine ⟨hU, block_halOp C, hU, one_pos, le_rfl, ?_⟩
  rw [block_halOp, Complex.ofReal_one, one_smul, sub_self, norm_zero]

/-- **Liu26 p. 8** ("each block admits an exact `(g, 1, 0)`-block encoding"), with the dilation of
`K/g` (Liu26 p. 16): `‖K/g‖ ≤ 1`, so `Hal(K/g)` is unitary, and `g` times its block is `K`. -/
theorem scaledBlockEncoding_claim : ScaledBlockEncoding := by
  intro k K g hg hK
  have hg' : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg.ne'
  have hC : ‖(g : ℂ)⁻¹ • K‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hg.le]
    calc g⁻¹ * ‖K‖ ≤ g⁻¹ * g := mul_le_mul_of_nonneg_left hK (inv_nonneg.2 hg.le)
      _ = 1 := inv_mul_cancel₀ hg.ne'
  refine ⟨halOp_mem_unitaryGroup hC, hg, le_rfl, ?_⟩
  rw [block_halOp, smul_smul, mul_inv_cancel₀ hg', one_smul, sub_self, norm_zero]

/-- **Liu26 p. 16** and **YZZ26 Eqs. (53)–(55)**: `Hal(C)(|0⟩ ⊗ ψ) = |0⟩ ⊗ Cψ +
|1⟩ ⊗ (I − C†C)^{1/2}ψ`. The input has no flag-`1` part, so the output at `|b⟩|x⟩` is the
flag-`0` column of block row `b` applied to `ψ`: `C` for `b = 0`, `(I − C†C)^{1/2}` for `b = 1`. -/
theorem flagZeroAction_claim : FlagZeroAction := by
  intro k C _ ψ
  ext z
  obtain ⟨s, rfl⟩ := (flagEquiv k).symm.surjective z
  have hL : act (halOp C) (tensor (ket ![0]) ψ) ((flagEquiv k).symm s) =
      ∑ y, hal C s (Sum.inl y) * ψ y := by
    rw [act_apply, sum_flagEquiv, Fintype.sum_sum_type]
    simp only [halOp_apply]
    simp only [flagEquiv_symm_inl, flagEquiv_symm_inr, tensor_at_append, ket_apply_self,
      ket_flag_zero_one, one_mul, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  rw [hL, PiLp.add_apply]
  rcases s with x | x
  · simp only [flagEquiv_symm_inl, tensor_at_append, ket_apply_self, ket_flag_one_zero, one_mul,
      zero_mul, add_zero, act_apply, hal, fromBlocks_apply₁₁]
  · simp only [flagEquiv_symm_inr, tensor_at_append, ket_apply_self, ket_flag_zero_one, one_mul,
      zero_mul, zero_add, act_apply, hal, fromBlocks_apply₂₁]

/-- **Liu26 p. 16** ("for padding, `A = 0` and `V = X_F ⊗ I_T`"): `Hal(0) = [[0, I], [I, 0]]`,
since `(I − 0)^{1/2} = I`, and this is `X ⊗ I` with `X` on the flag. -/
theorem padding_claim : Padding := by
  intro k
  have h0 : hal (0 : Op k) = fromBlocks 0 1 1 0 := by
    simp only [hal, conjTranspose_zero, Matrix.mul_zero, sub_zero, sqrt_one_matrix, neg_zero]
  ext z z'
  obtain ⟨s, rfl⟩ := (flagEquiv k).symm.surjective z
  obtain ⟨t, rfl⟩ := (flagEquiv k).symm.surjective z'
  rw [halOp_apply, h0, reindex_apply, submatrix_apply, kroneckerMap_apply]
  rcases s with x | x <;> rcases t with y | y <;>
    simp [flagEquiv_symm_inl, flagEquiv_symm_inr, Fin.appendEquiv_symm_apply, op1, pauliXMat,
      one_apply]

end

end QAlgLib.HALMOSDIL
