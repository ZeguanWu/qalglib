import QCertBench.AGGWTOMO.Impl

/-!
# AGGWTOMO: wires side by side, and the ancilla trick

* `prodEmb w₁ w₂`: two wire maps side by side; `embed_prodEmb_kron`: an operator `A ⊗ B` placed
  through it is `(A on w₁) ⊗ (B on w₂)`.
* `embed_ext_anc`: an operator on an ancilla `e` (wire `0`) and `k` wires, which acts on `|0⟩|u⟩`
  as `|0⟩ Y|u⟩`, placed on the ancilla and wires `w` acts on `|0⟩|v⟩` as `|0⟩ (Y on w)|v⟩`.
* `tkt`: for a projector `Π` commuting with `Ṽ`, `T K T` with `T = |·⟩⟨·| ⊗ (1 − Π) + X ⊗ Π` and
  `K = controlled Ṽ` (control `e`) acts on `|0⟩|u⟩` as `|0⟩ ((1 − Π) + ṼΠ)|u⟩`.
-/

namespace QCertBench.AGGWTOMO

open QCertBench.CIRCUIT QCertBench.Query QCertBench.HAMSIM QCertBench.BLOCKENC
open QCertBench.JORDANGRAD Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ## Two wire maps side by side -/

section Prod

variable {p q n₁ n₂ : ℕ}

/-- `w₁` on the first `p` wires and `w₂` on the next `q`, into `n₁ + n₂` wires. -/
def prodEmb (w₁ : Fin p ↪ Fin n₁) (w₂ : Fin q ↪ Fin n₂) : Fin (p + q) ↪ Fin (n₁ + n₂) :=
  ⟨fun i => Fin.addCases (fun a => Fin.castAdd n₂ (w₁ a)) (fun b => Fin.natAdd n₁ (w₂ b)) i, by
    intro i j h
    induction i using Fin.addCases with
    | left a =>
      induction j using Fin.addCases with
      | left a' =>
        simp only [Fin.addCases_left] at h
        rw [w₁.injective (Fin.castAdd_injective _ _ h)]
      | right b' =>
        simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h (castAdd_ne_natAdd _ _)
    | right b =>
      induction j using Fin.addCases with
      | left a' =>
        simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h.symm (castAdd_ne_natAdd _ _)
      | right b' =>
        simp only [Fin.addCases_right] at h
        rw [w₂.injective (Fin.natAdd_injective _ _ h)]⟩

lemma prodEmb_left (w₁ : Fin p ↪ Fin n₁) (w₂ : Fin q ↪ Fin n₂) (a : Fin p) :
    prodEmb w₁ w₂ (Fin.castAdd q a) = Fin.castAdd n₂ (w₁ a) := by
  show Fin.addCases (motive := fun _ => Fin (n₁ + n₂)) (fun a => Fin.castAdd n₂ (w₁ a))
    (fun b => Fin.natAdd n₁ (w₂ b)) (Fin.castAdd q a) = _
  rw [Fin.addCases_left]

lemma prodEmb_right (w₁ : Fin p ↪ Fin n₁) (w₂ : Fin q ↪ Fin n₂) (b : Fin q) :
    prodEmb w₁ w₂ (Fin.natAdd p b) = Fin.natAdd n₁ (w₂ b) := by
  show Fin.addCases (motive := fun _ => Fin (n₁ + n₂)) (fun a => Fin.castAdd n₂ (w₁ a))
    (fun b => Fin.natAdd n₁ (w₂ b)) (Fin.natAdd p b) = _
  rw [Fin.addCases_right]

lemma append_comp_prodEmb (w₁ : Fin p ↪ Fin n₁) (w₂ : Fin q ↪ Fin n₂) (z₁ : Qubits n₁)
    (z₂ : Qubits n₂) : Fin.append z₁ z₂ ∘ prodEmb w₁ w₂ = Fin.append (z₁ ∘ w₁) (z₂ ∘ w₂) := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [prodEmb_left, Fin.append_left]
  · simp [prodEmb_right, Fin.append_right]

lemma agree_prodEmb_iff (w₁ : Fin p ↪ Fin n₁) (w₂ : Fin q ↪ Fin n₂) (z₁ z₁' : Qubits n₁)
    (z₂ z₂' : Qubits n₂) :
    Agree (prodEmb w₁ w₂) (Fin.append z₁ z₂) (Fin.append z₁' z₂') ↔
      Agree w₁ z₁ z₁' ∧ Agree w₂ z₂ z₂' := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := h (Fin.castAdd n₂ j) (fun i => by
        induction i using Fin.addCases with
        | left a =>
          rw [prodEmb_left]
          intro he
          exact hj a (Fin.castAdd_injective _ _ he)
        | right b =>
          rw [prodEmb_right]
          exact fun he => castAdd_ne_natAdd _ _ he.symm)
      simpa [Fin.append_left] using this
    · have := h (Fin.natAdd n₁ j) (fun i => by
        induction i using Fin.addCases with
        | left a =>
          rw [prodEmb_left]
          exact castAdd_ne_natAdd _ _
        | right b =>
          rw [prodEmb_right]
          intro he
          exact hj b (Fin.natAdd_injective _ _ he))
      simpa [Fin.append_right] using this
  · rintro ⟨h₁, h₂⟩ j hj
    induction j using Fin.addCases with
    | left a =>
      rw [Fin.append_left, Fin.append_left]
      refine h₁ a fun i hi => hj (Fin.castAdd q i) ?_
      rw [prodEmb_left, hi]
    | right b =>
      rw [Fin.append_right, Fin.append_right]
      refine h₂ b fun i hi => hj (Fin.natAdd p i) ?_
      rw [prodEmb_right, hi]

lemma eq_append_split {m n : ℕ} (z : Qubits (m + n)) :
    z = Fin.append (fun i => z (Fin.castAdd n i)) (fun j => z (Fin.natAdd m j)) :=
  (eq_append_iff z _ _).2 ⟨rfl, rfl⟩

/-- `A ⊗ B` placed through `w₁` side by side with `w₂` is `(A on w₁) ⊗ (B on w₂)`. -/
lemma embed_prodEmb_kron (w₁ : Fin p ↪ Fin n₁) (w₂ : Fin q ↪ Fin n₂) (A : Op p) (B : Op q) :
    embed (prodEmb w₁ w₂) (reindex (Fin.appendEquiv p q) (Fin.appendEquiv p q) (A ⊗ₖ B)) =
      reindex (Fin.appendEquiv n₁ n₂) (Fin.appendEquiv n₁ n₂) (embed w₁ A ⊗ₖ embed w₂ B) := by
  ext z z'
  rw [eq_append_split z, eq_append_split z']
  set z₁ := fun i => z (Fin.castAdd n₂ i)
  set z₂ := fun j => z (Fin.natAdd n₁ j)
  set z₁' := fun i => z' (Fin.castAdd n₂ i)
  set z₂' := fun j => z' (Fin.natAdd n₁ j)
  rw [embed_apply, append_comp_prodEmb, append_comp_prodEmb, reindex_apply, reindex_apply,
    submatrix_apply, submatrix_apply, kroneckerMap_apply, kroneckerMap_apply,
    Fin.appendEquiv_symm_apply, Fin.appendEquiv_symm_apply, Fin.appendEquiv_symm_apply,
    Fin.appendEquiv_symm_apply, embed_apply, embed_apply]
  simp only [Fin.append_left, Fin.append_right]
  have hiff := agree_prodEmb_iff w₁ w₂ z₁ z₁' z₂ z₂'
  by_cases h : Agree (prodEmb w₁ w₂) (Fin.append z₁ z₂) (Fin.append z₁' z₂')
  · rw [if_pos h, if_pos (hiff.1 h).1, if_pos (hiff.1 h).2]
  · rw [if_neg h]
    by_cases h₁ : Agree w₁ z₁ z₁'
    · rw [if_neg (fun h₂ => h (hiff.2 ⟨h₁, h₂⟩)), mul_zero]
    · rw [if_neg h₁, zero_mul]

end Prod

/-! ## The ancilla first -/

section Anc

variable {k N : ℕ}

/-- The block `⟨a| X |b⟩` of an operator on one qubit (wire `0`) and `k` wires. -/
def blk (X : Op (1 + k)) (a b : Qubits 1) : Op k :=
  Matrix.of fun y y' => X (Fin.append a y) (Fin.append b y')

lemma block_decomp (X : Op (1 + k)) :
    X = ∑ a : Qubits 1, ∑ b : Qubits 1,
      reindex (Fin.appendEquiv 1 k) (Fin.appendEquiv 1 k) (Matrix.single a b 1 ⊗ₖ blk X a b) := by
  ext z z'
  rw [eq_append_split z, eq_append_split z']
  simp only [Matrix.sum_apply, reindex_apply, submatrix_apply, kroneckerMap_apply,
    Fin.appendEquiv_symm_apply, Fin.append_left, Fin.append_right, blk, of_apply,
    Matrix.single_apply]
  rw [Finset.sum_eq_single (fun i => z (Fin.castAdd k i))]
  · rw [Finset.sum_eq_single (fun i => z' (Fin.castAdd k i))]
    · simp
    · intro b _ hb
      simp [hb, Ne.symm hb]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha, Ne.symm ha]
  · simp

lemma blk_zero_of_act {X : Op (1 + k)} {Y : Op k}
    (h : ∀ u : State k, act X (tensor (ket 0) u) = tensor (ket 0) (act Y u)) (a : Qubits 1) :
    blk X a 0 = if a = 0 then Y else 0 := by
  ext y y'
  rw [blk, of_apply]
  have h2 : X (Fin.append a y) (Fin.append 0 y') =
      (act X (tensor (ket 0) (ket y'))) (Fin.append a y) := by
    rw [tensor_ket, act_ket]
  have hl : (fun i => Fin.append a y (Fin.castAdd k i)) = a := funext fun i => Fin.append_left a y i
  have hr : (fun j => Fin.append a y (Fin.natAdd 1 j)) = y := funext fun j => Fin.append_right a y j
  rw [h2, h, tensor_apply, hl, hr, act_ket, ket_apply]
  split_ifs with ha <;> simp

/-- **Placing an ancilla-preserving operator.** If `X` acts on `|0⟩|u⟩` as `|0⟩Y|u⟩`, then `X`
placed on the ancilla (wire `0`) and the wires `w` acts on `|0⟩|v⟩` as `|0⟩ (Y on w)|v⟩`. -/
lemma embed_ext_anc (w : Fin k ↪ Fin N) {X : Op (1 + k)} {Y : Op k}
    (h : ∀ u : State k, act X (tensor (ket 0) u) = tensor (ket 0) (act Y u)) (v : State N) :
    act (embed (prodEmb (Function.Embedding.refl (Fin 1)) w) X) (tensor (ket 0) v) =
      tensor (ket 0) (act (embed w Y) v) := by
  conv_lhs => rw [block_decomp X]
  simp only [embed_sum, act_sum, ContinuousLinearMap.sum_apply, embed_prodEmb_kron, embed_refl,
    act_reindex_kronecker]
  rw [Finset.sum_comm, ← qubit1Equiv.sum_comp, Fin.sum_univ_two]
  have hs : ∀ b : Qubits 1, act (Matrix.single (0 : Qubits 1) b 1) (ket 0) = ket 0 ∨ True :=
    fun _ => Or.inr trivial
  clear hs
  have hcol : ∀ a b : Qubits 1, act (Matrix.single a b 1) (ket (0 : Qubits 1)) =
      if b = 0 then ket a else 0 := by
    intro a b
    ext y
    rw [act_ket]
    show Matrix.single a b 1 y 0 = (if b = 0 then ket a else 0) y
    by_cases hb : b = 0
    · subst hb
      rw [if_pos rfl, ket_apply, Matrix.single_apply]
      by_cases hy : y = a
      · simp [hy]
      · have hay : ¬ a = y := fun h => hy h.symm
        simp [hy, hay]
    · rw [if_neg hb, Matrix.single_apply]
      simp [hb, Ne.symm hb]
  simp only [hcol, qubit1Equiv_apply, ← qubits1_zero]
  have h10 : (![1] : Qubits 1) ≠ 0 := by rw [qubits1_zero]; exact vec1_zero_ne_one.symm
  simp only [if_neg h10, if_true, KICKBACK.tensor_sum_left]
  rw [← qubit1Equiv.sum_comp, Fin.sum_univ_two, qubit1Equiv_apply, qubit1Equiv_apply,
    ← qubits1_zero, blk_zero_of_act h, blk_zero_of_act h, if_pos rfl, if_neg h10, embed_zero,
    act_zero, ContinuousLinearMap.zero_apply]
  have hz : ∀ φ : State 1, tensor φ (0 : State N) = 0 := fun φ => by
    ext z
    simp [tensor_apply]
  have hz' : ∀ v : State N, tensor (0 : State 1) v = 0 := fun v => tensor_zero_left v
  simp [hz, hz']

end Anc

/-! ## `T K T` -/

section TKT

variable {n : ℕ}

/-- `T = I ⊗ (1 − Π) + X ⊗ Π` with the ancilla first: flip the ancilla where `Π`. -/
def tOp (Pi : Op n) : Op (1 + n) :=
  reindex (Fin.appendEquiv 1 n) (Fin.appendEquiv 1 n)
    ((1 : Op 1) ⊗ₖ (1 - Pi) + Gate.X.mat ⊗ₖ Pi)

lemma act_reindex_two (A C : Op 1) (B D : Op n) (u : State 1) (v : State n) :
    act (reindex (Fin.appendEquiv 1 n) (Fin.appendEquiv 1 n) (A ⊗ₖ B + C ⊗ₖ D)) (tensor u v) =
      tensor (act A u) (act B v) + tensor (act C u) (act D v) := by
  rw [act_reindex_add, ContinuousLinearMap.add_apply, act_reindex_kronecker,
    act_reindex_kronecker]

lemma act_X_zero : act Gate.X.mat (ket (0 : Qubits 1)) = ket ![1] := by
  rw [qubits1_zero]
  ext y
  rw [act_ket, ket_apply]
  show op1 pauliXMat y ![0] = if y = ![1] then 1 else 0
  rw [CIRCUIT.qubits1_eq y, op1_apply]
  generalize y 0 = c
  fin_cases c <;> simp [pauliXMat, vec1_inj]

lemma act_X_one : act Gate.X.mat (ket (![1] : Qubits 1)) = ket 0 := by
  rw [qubits1_zero]
  ext y
  rw [act_ket, ket_apply]
  show op1 pauliXMat y ![1] = if y = ![0] then 1 else 0
  rw [CIRCUIT.qubits1_eq y, op1_apply]
  generalize y 0 = c
  fin_cases c <;> simp [pauliXMat, vec1_inj]

lemma tensor_zero_right' {m : ℕ} (u : State 1) : tensor u (0 : State m) = 0 := by
  ext z
  simp [tensor_apply]

lemma act_sub_one (P : Op n) (u : State n) : act (1 - P) u = u - act P u := by
  rw [act_sub', act_one, ContinuousLinearMap.one_apply]

/-- `T K T` on `|0⟩|u⟩`, for a projector `Π` commuting with `Ṽ`. -/
theorem tkt (Pi V : Op n) (hP : Pi * Pi = Pi) (hc : Pi * V = V * Pi) (u : State n) :
    act (tOp Pi * controlled V * tOp Pi) (tensor (ket 0) u) =
      tensor (ket 0) (act (1 - Pi + V * Pi) u) := by
  have h1 : act (tOp Pi) (tensor (ket 0) u) =
      tensor (ket 0) (act (1 - Pi) u) + tensor (ket ![1]) (act Pi u) := by
    rw [tOp, act_reindex_two, act_one, ContinuousLinearMap.one_apply, act_X_zero]
  have hK0 : ∀ v : State n, act (controlled V) (tensor (ket 0) v) = tensor (ket 0) v := fun v => by
    rw [qubits1_zero, act_controlled_tensor]
    simp [act_one]
  have hK1 : ∀ v : State n, act (controlled V) (tensor (ket ![1]) v) =
      tensor (ket ![1]) (act V v) := fun v => by
    rw [act_controlled_tensor]
    simp
  have hT0 : ∀ v : State n, act (tOp Pi) (tensor (ket 0) v) =
      tensor (ket 0) (act (1 - Pi) v) + tensor (ket ![1]) (act Pi v) := fun v => by
    rw [tOp, act_reindex_two, act_one, ContinuousLinearMap.one_apply, act_X_zero]
  have hT1 : ∀ v : State n, act (tOp Pi) (tensor (ket ![1]) v) =
      tensor (ket ![1]) (act (1 - Pi) v) + tensor (ket 0) (act Pi v) := fun v => by
    rw [tOp, act_reindex_two, act_one, ContinuousLinearMap.one_apply, act_X_one]
  rw [act_mul, act_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, h1, map_add,
    hK0, hK1, map_add, hT0, hT1]
  -- collect the operator identities
  have o1 : (1 - Pi) * (1 - Pi) = 1 - Pi := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hP, sub_self, sub_zero]
  have o2 : Pi * (1 - Pi) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have o3 : (1 - Pi) * (V * Pi) = 0 := by
    rw [sub_mul, one_mul, ← mul_assoc, hc, mul_assoc, hP, sub_self]
  have o4 : Pi * (V * Pi) = V * Pi := by rw [← mul_assoc, hc, mul_assoc, hP]
  have comp : ∀ A B : Op n, act A (act B u) = act (A * B) u := fun A B => by
    rw [act_mul]
    rfl
  have comp3 : ∀ A B C : Op n, act A (act B (act C u)) = act (A * (B * C)) u := fun A B C => by
    rw [act_mul, act_mul]
    rfl
  have e1 : act (1 - Pi) (act (1 - Pi) u) = act (1 - Pi) u := by rw [comp, o1]
  have e2 : act Pi (act (1 - Pi) u) = 0 := by
    rw [comp, o2, act_zero, ContinuousLinearMap.zero_apply]
  have e3 : act (1 - Pi) (act V (act Pi u)) = 0 := by
    rw [comp3, o3, act_zero, ContinuousLinearMap.zero_apply]
  have e4 : act Pi (act V (act Pi u)) = act (V * Pi) u := by rw [comp3, o4]
  rw [e1, e2, e3, e4]
  rw [show tensor (ket (![1] : Qubits 1)) (0 : State n) = 0 from tensor_zero_right' _]
  rw [act_add, ContinuousLinearMap.add_apply, KICKBACK.tensor_add_right]
  abel

end TKT

end

end QCertBench.AGGWTOMO
