import QCertBench.LCUCW.Statement
import QCertBench.LCU2.Main

/-!
# LCUCW: ancilla layers

Facts about `layers`, `lift`, `zeros`, `blockAll` and `pZero`:
* `I ⊗ M` acts on the base (`act_lift_zeros`), keeps unitarity (`lift_mem_unitaryGroup`), is linear
  and has block `M` (`blockAll_lift`);
* `blockAll` is linear;
* **the key identity** (`pZero_act_zeros`): projecting every ancilla of `M(|0…0⟩ ⊗ y)` onto `|0⟩`
  gives `|0…0⟩ ⊗ blockAll(M) y`;
* `pZero` is a projection commuting with every `I ⊗ M`.

The successor cases are proved on `1 + layers m j` (a generic `1 + s`) and transferred by `exact`,
since `layers m (j + 1)` unfolds to `1 + layers m j` only by definitional unfolding.
-/

namespace QCertBench.LCUCW

open Matrix QCertBench.CIRCUIT QCertBench.LCUEXACT QCertBench.LCU2
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

variable {m : ℕ}

/-! ## Two disjoint registers -/

section Generic

variable {s : ℕ}

lemma act_embed_natAdd_tensor (N : Op s) (u : State 1) (v : State s) :
    act (embed (Fin.natAddEmb 1) N) (tensor u v) = tensor u (act N v) := by
  rw [embed_natAddEmb, act_reindex_kronecker, act_one, ContinuousLinearMap.one_apply]

lemma embed_castAdd_comm_natAdd (P : Op 1) (N : Op s) :
    embed (Fin.castAddEmb s) P * embed (Fin.natAddEmb 1) N =
      embed (Fin.natAddEmb 1) N * embed (Fin.castAddEmb s) P := by
  rw [embed_castAddEmb, embed_natAddEmb, reindex_mul_reindex, reindex_mul_reindex, ← mul_kronecker_mul,
    ← mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]

lemma op_eq_of_act {M N : Op s} (h : ∀ y : State s, act M y = act N y) : M = N := by
  apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits s)).injective
  exact ContinuousLinearMap.ext h

/-- `block (I ⊗ N) = N`. -/
lemma block_embed_natAdd (N : Op s) : BLOCKENC.block (a := 1) (embed (Fin.natAddEmb 1) N) = N := by
  refine op_eq_of_act fun y => ?_
  have h := measProj_act_tensor_zero (embed (Fin.natAddEmb 1) N) y
  rw [act_embed_natAdd_tensor, qubit1_zero, LCU2.measProj_tensor_ket, if_pos rfl] at h
  exact (tensor_ket_zero_inj h).symm

lemma block_one : BLOCKENC.block (a := 1) (1 : Op (1 + s)) = 1 := by
  have h := block_embed_natAdd (s := s) 1
  rwa [embed_one] at h

lemma block_add (M N : Op (1 + s)) :
    BLOCKENC.block (a := 1) (M + N) = BLOCKENC.block (a := 1) M + BLOCKENC.block (a := 1) N := by
  simp only [BLOCKENC.block, Matrix.mul_add, Matrix.add_mul]

lemma block_smul (c : ℂ) (M : Op (1 + s)) :
    BLOCKENC.block (a := 1) (c • M) = c • BLOCKENC.block (a := 1) M := by
  simp only [BLOCKENC.block, Matrix.mul_smul, Matrix.smul_mul]

/-- One layer of `pZero`: `|0⟩⟨0| ⊗ N`. -/
lemma layer_comm (Q : Op 1) (N L : Op s) (h : N * L = L * N) :
    embed (Fin.castAddEmb s) Q * embed (Fin.natAddEmb 1) N * embed (Fin.natAddEmb 1) L =
      embed (Fin.natAddEmb 1) L * (embed (Fin.castAddEmb s) Q * embed (Fin.natAddEmb 1) N) := by
  have hZL : embed (Fin.natAddEmb 1) N * embed (Fin.natAddEmb 1) L =
      embed (Fin.natAddEmb 1) L * embed (Fin.natAddEmb 1) N := by
    rw [← embed_mul, h, embed_mul]
  rw [mul_assoc, hZL, ← mul_assoc, embed_castAdd_comm_natAdd, mul_assoc]

lemma layer_conjTranspose (Q : Op 1) (N : Op s) (hQ : Qᴴ = Q) (hN : Nᴴ = N) :
    (embed (Fin.castAddEmb s) Q * embed (Fin.natAddEmb 1) N)ᴴ =
      embed (Fin.castAddEmb s) Q * embed (Fin.natAddEmb 1) N := by
  rw [conjTranspose_mul, ← embed_conjTranspose, ← embed_conjTranspose, hQ, hN,
    embed_castAdd_comm_natAdd]

lemma layer_mul_self (Q : Op 1) (N : Op s) (hQ : Q * Q = Q) (hN : N * N = N) :
    embed (Fin.castAddEmb s) Q * embed (Fin.natAddEmb 1) N *
        (embed (Fin.castAddEmb s) Q * embed (Fin.natAddEmb 1) N) =
      embed (Fin.castAddEmb s) Q * embed (Fin.natAddEmb 1) N := by
  have hc := embed_castAdd_comm_natAdd Q N
  calc embed (Fin.castAddEmb s) Q * embed (Fin.natAddEmb 1) N *
        (embed (Fin.castAddEmb s) Q * embed (Fin.natAddEmb 1) N)
      = embed (Fin.castAddEmb s) Q * (embed (Fin.natAddEmb 1) N * embed (Fin.castAddEmb s) Q) *
          embed (Fin.natAddEmb 1) N := by simp only [mul_assoc]
    _ = embed (Fin.castAddEmb s) Q * (embed (Fin.castAddEmb s) Q * embed (Fin.natAddEmb 1) N) *
          embed (Fin.natAddEmb 1) N := by rw [hc]
    _ = embed (Fin.castAddEmb s) (Q * Q) * embed (Fin.natAddEmb 1) (N * N) := by
          rw [embed_mul, embed_mul]; simp only [mul_assoc]
    _ = embed (Fin.castAddEmb s) Q * embed (Fin.natAddEmb 1) N := by rw [hQ, hN]

end Generic

/-! ## `lift`, `zeros`, `blockAll` -/

lemma lift_succ (j : ℕ) (M : Op m) : lift m (j + 1) M = embed (Fin.natAddEmb 1) (lift m j M) := rfl

lemma act_lift_zeros (j : ℕ) (M : Op m) (y : State m) :
    act (lift m j M) (zeros m j y) = zeros m j (act M y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show act (n := 1 + layers m j) (embed (Fin.natAddEmb 1) (lift m j M))
        (tensor (ket (0 : Qubits 1)) (zeros m j y)) = tensor (ket (0 : Qubits 1)) (zeros m j (act M y))
    rw [act_embed_natAdd_tensor, ih]

lemma lift_mem_unitaryGroup (j : ℕ) {M : Op m} (hM : M ∈ unitaryGroup (Qubits m) ℂ) :
    lift m j M ∈ unitaryGroup (Qubits (layers m j)) ℂ := by
  induction j with
  | zero => exact hM
  | succ j ih => exact embed_mem_unitaryGroup _ ih

lemma lift_add (j : ℕ) (M N : Op m) : lift m j (M + N) = lift m j M + lift m j N := by
  induction j with
  | zero => rfl
  | succ j ih => exact (congrArg (embed (Fin.natAddEmb 1)) ih).trans (embed_add _ _ _)

lemma lift_smul (j : ℕ) (c : ℂ) (M : Op m) : lift m j (c • M) = c • lift m j M := by
  induction j with
  | zero => rfl
  | succ j ih => exact (congrArg (embed (Fin.natAddEmb 1)) ih).trans (embed_smul _ _ _)

lemma lift_mul (j : ℕ) (M N : Op m) : lift m j (M * N) = lift m j M * lift m j N := by
  induction j with
  | zero => rfl
  | succ j ih => exact (congrArg (embed (Fin.natAddEmb 1)) ih).trans (embed_mul _ _ _)

lemma lift_one (j : ℕ) : lift m j (1 : Op m) = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => exact (congrArg (embed (Fin.natAddEmb 1)) ih).trans (embed_one _)

lemma lift_neg (j : ℕ) (M : Op m) : lift m j (-M) = -lift m j M := by
  have h := lift_smul j (-1) M
  simpa using h

lemma lift_sub (j : ℕ) (M N : Op m) : lift m j (M - N) = lift m j M - lift m j N := by
  rw [sub_eq_add_neg, lift_add, lift_neg, ← sub_eq_add_neg]

lemma norm_zeros (j : ℕ) (y : State m) : ‖zeros m j y‖ = ‖y‖ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show ‖tensor (ket (0 : Qubits 1)) (zeros m j y)‖ = ‖y‖
    rw [norm_tensor, norm_ket, one_mul, ih]

lemma zeros_add (j : ℕ) (y z : State m) : zeros m j (y + z) = zeros m j y + zeros m j z := by
  induction j with
  | zero => rfl
  | succ j ih => exact (congrArg (tensor (ket (0 : Qubits 1))) ih).trans (tensor_add_right _ _ _)

lemma zeros_smul (j : ℕ) (c : ℂ) (y : State m) : zeros m j (c • y) = c • zeros m j y := by
  induction j with
  | zero => rfl
  | succ j ih => exact (congrArg (tensor (ket (0 : Qubits 1))) ih).trans (tensor_smul_right _ _ _)

lemma zeros_sub (j : ℕ) (y z : State m) : zeros m j (y - z) = zeros m j y - zeros m j z := by
  have h := zeros_smul j (-1) z
  rw [sub_eq_add_neg, sub_eq_add_neg, zeros_add, ← neg_one_smul ℂ z, h, neg_one_smul]

lemma blockAll_add (j : ℕ) (M N : Op (layers m j)) :
    blockAll m j (M + N) = blockAll m j M + blockAll m j N := by
  induction j with
  | zero => rfl
  | succ j ih => exact (congrArg (blockAll m j) (block_add (s := layers m j) M N)).trans (ih _ _)

lemma blockAll_smul (j : ℕ) (c : ℂ) (M : Op (layers m j)) :
    blockAll m j (c • M) = c • blockAll m j M := by
  induction j with
  | zero => rfl
  | succ j ih => exact (congrArg (blockAll m j) (block_smul (s := layers m j) c M)).trans (ih _)

lemma blockAll_neg (j : ℕ) (M : Op (layers m j)) : blockAll m j (-M) = -blockAll m j M := by
  have h := blockAll_smul j (-1) M
  simpa using h

lemma blockAll_one (j : ℕ) : blockAll m j (1 : Op (layers m j)) = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => exact (congrArg (blockAll m j) (block_one (s := layers m j))).trans ih

lemma blockAll_lift (j : ℕ) (M : Op m) : blockAll m j (lift m j M) = M := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (congrArg (blockAll m j) (block_embed_natAdd (s := layers m j) (lift m j M))).trans ih

/-! ## The projection onto all ancillas in `|0⟩` -/

/-- **The key identity**: `pZero (M (|0…0⟩ ⊗ y)) = |0…0⟩ ⊗ blockAll(M) y`. -/
theorem pZero_act_zeros (j : ℕ) (M : Op (layers m j)) (y : State m) :
    act (pZero m j) (act M (zeros m j y)) = zeros m j (act (blockAll m j M) y) := by
  induction j with
  | zero =>
    exact ContinuousLinearMap.ext_iff.1 (act_one (n := m)) (act (n := m) M y)
  | succ j ih =>
    have hM := measProj_act_tensor_zero (b := 1) (s := layers m j) M (zeros m j y)
    rw [measProj_eq] at hM
    have key : act (embed (Fin.castAddEmb (layers m j)) (proj (0 : Qubits 1)) *
          embed (Fin.natAddEmb 1) (pZero m j))
        (act (n := 1 + layers m j) M (tensor (ket (0 : Qubits 1)) (zeros m j y))) =
        tensor (ket (0 : Qubits 1)) (zeros m j (act (blockAll m j (BLOCKENC.block (a := 1) M)) y)) := by
      rw [embed_castAdd_comm_natAdd, act_mul, ContinuousLinearMap.mul_apply, hM,
        act_embed_natAdd_tensor, ih]
    exact key

lemma pZero_zeros (j : ℕ) (y : State m) : act (pZero m j) (zeros m j y) = zeros m j y := by
  have h := pZero_act_zeros j 1 y
  rwa [act_one, ContinuousLinearMap.one_apply, blockAll_one, act_one,
    ContinuousLinearMap.one_apply] at h

lemma pZero_comm_lift (j : ℕ) (M : Op m) : pZero m j * lift m j M = lift m j M * pZero m j := by
  induction j with
  | zero => show (1 : Op m) * M = M * 1; rw [one_mul, mul_one]
  | succ j ih => exact layer_comm (s := layers m j) (proj 0) (pZero m j) (lift m j M) ih

lemma pZero_conjTranspose (j : ℕ) : (pZero m j)ᴴ = pZero m j := by
  induction j with
  | zero => exact conjTranspose_one
  | succ j ih => exact layer_conjTranspose (s := layers m j) (proj 0) (pZero m j) (proj_conjTranspose 0) ih

lemma pZero_mul_self (j : ℕ) : pZero m j * pZero m j = pZero m j := by
  induction j with
  | zero => exact mul_one 1
  | succ j ih => exact layer_mul_self (s := layers m j) (proj 0) (pZero m j) (proj_mul_self 0) ih

end

end QCertBench.LCUCW
