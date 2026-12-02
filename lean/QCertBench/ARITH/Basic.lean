import QCertBench.ARITH.Statement
import QCertBench.AA.Reflect0

/-!
# ARITH: `X`, `CNOT` and Toffoli on basis states, and one gate made reversible

* `X`, `CNOT` and Toffoli permute basis states: on wires of a larger register they change only
  the target bit, to `1 - y_t`, `y_t + y_s` and `y_t + y_a y_b` (`act_xC`, `act_cnotC`,
  `act_toffC`). This proves the claim `ToffoliGate`.
* `gadget ν t G` is Lin Lin's Eq. (1.75) for one gate `G` of a Boolean circuit: it XORs `G`'s
  value on the wires `ν` into the wire `t` (`act_gadget`), with at most three gates of the set
  (`length_gadget_le`, `inGateSet_of_mem_gadget`).

The basis-state lemmas `act_embed_ket_of_perm`, `act_X_wire` and `act_mul_apply` come from item
`AA` (`QCertBench.AA.Reflect0`).
-/

namespace QCertBench.ARITH

open QCertBench.CIRCUIT QCertBench.AA Matrix

noncomputable section

variable {k N : ℕ}

/-! ## Basis labels -/

lemma qubits2_eq (z : Qubits 2) : z = ![z 0, z 1] := by
  funext i
  fin_cases i <;> rfl

lemma qubits3_eq (z : Qubits 3) : z = ![z 0, z 1, z 2] := by
  funext i
  fin_cases i <;> rfl

/-- `x` with the wires `w` overwritten by its own bits, except bit `i`, which becomes `v`, is `x`
with wire `w i` set to `v`. -/
lemma fill_update (w : Fin k ↪ Fin N) (y : Qubits N) (i : Fin k) (v : Fin 2) :
    fill w (Function.update (y ∘ w) i v) y = Function.update y (w i) v := by
  funext j
  by_cases hj : ∃ i', w i' = j
  · obtain ⟨i', rfl⟩ := hj
    rw [show fill w (Function.update (y ∘ w) i v) y (w i') = Function.update (y ∘ w) i v i' from
      congrFun (fill_comp w _ y) i']
    by_cases hi : i' = i
    · subst hi
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hi, Function.update_of_ne (w.injective.ne hi)]
      rfl
  · rw [← (agree_fill w (Function.update (y ∘ w) i v) y) j fun i' h => hj ⟨i', h⟩,
      Function.update_of_ne fun h => hj ⟨i, h.symm⟩]

/-- A gate that changes only bit `i` of a basis label, to `F z`, changes only bit `w i` of a
larger label when placed on the wires `w`. -/
lemma act_embed_update (w : Fin k ↪ Fin N) {U : Op k} (i : Fin k) (F : Qubits k → Fin 2)
    (hU : ∀ z, act U (ket z) = ket (Function.update z i (F z))) (y : Qubits N) :
    act (embed w U) (ket y) = ket (Function.update y (w i) (F (y ∘ w))) := by
  rw [act_embed_ket_of_perm w _ hU, fill_update]

/-! ## `CNOT` and Toffoli on their own wires -/

/-- `CNOT|a, b⟩ = |a, b ⊕ a⟩` (CIRCUIT's `GateActions`). -/
lemma act_cnot_ket (z : Qubits 2) :
    act Gate.CNOT.mat (ket z) = ket (Function.update z 1 (z 1 + z 0)) := by
  have h := gate_actions.2.2.2.2.1 (z 0) (z 1)
  rw [← qubits2_eq z] at h
  rw [h]
  congr 1
  funext i
  fin_cases i
  · rfl
  · show z 0 + z 1 = Function.update z 1 (z 1 + z 0) 1
    rw [Function.update_self, add_comm]

/-- The controlled version of a basis permutation `σ` applies `σ` to the last wires when the
first bit is `1` (CIRCUIT's `act_controlled_tensor`). -/
lemma act_controlled_append {U : Op k} (σ : Qubits k → Qubits k)
    (hU : ∀ t, act U (ket t) = ket (σ t)) (b : Fin 2) (t : Qubits k) :
    act (controlled U) (ket (Fin.append ![b] t)) =
      ket (Fin.append ![b] (if b = 1 then σ t else t)) := by
  rw [← tensor_ket, act_controlled_tensor, ← tensor_ket]
  fin_cases b
  · simp [act_one]
  · simp [hU]

/-- **de Wolf §2.1.2:** the Toffoli gate "negates the third bit of its input if both of the first
two bits are 1": `|a, b, c⟩ ↦ |a, b, c ⊕ ab⟩`. -/
lemma act_toffoli_ket (a b c : Fin 2) :
    act toffoli.mat (ket ![a, b, c]) = ket ![a, b, c + a * b] := by
  have hsplit : (![a, b, c] : Qubits 3) = Fin.append ![a] ![b, c] := by
    funext i
    fin_cases i <;> rfl
  have hcnot : ∀ t : Qubits 2, act Gate.CNOT.mat (ket t) = ket ![t 0, t 0 + t 1] := by
    intro t
    have h := gate_actions.2.2.2.2.1 (t 0) (t 1)
    rwa [← qubits2_eq t] at h
  rw [hsplit]
  show act (controlled Gate.CNOT.mat) (ket (Fin.append ![a] ![b, c])) = _
  rw [act_controlled_append _ hcnot]
  congr 1
  funext i
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;> rfl

/-- The Toffoli gate changes only its third bit, to `z₂ + z₀ z₁`. -/
lemma act_toffoli_update (z : Qubits 3) :
    act toffoli.mat (ket z) = ket (Function.update z 2 (z 2 + z 0 * z 1)) := by
  have h := act_toffoli_ket (z 0) (z 1) (z 2)
  rw [← qubits3_eq z] at h
  rw [h]
  congr 1
  funext i
  fin_cases i
  · rfl
  · rfl
  · show z 2 + z 0 * z 1 = Function.update z 2 (z 2 + z 0 * z 1) 2
    rw [Function.update_self]

/-- **Claim `ToffoliGate`** (de Wolf §2.1.2). -/
theorem toffoli_gate : ToffoliGate := by
  refine ⟨act_toffoli_ket, fun a b => ?_, fun c => ?_⟩
  · rw [act_toffoli_ket]
    have h : ∀ a b : Fin 2, 0 + a * b = min a b := by decide
    rw [h]
  · rw [act_toffoli_ket]
    have h : ∀ c : Fin 2, c + 1 * 1 = 1 - c := by decide
    rw [h]

/-! ## Gates on wires of a register -/

lemma injective_vec2 {s t : Fin N} (h : s ≠ t) : Function.Injective (![s, t] : Fin 2 → Fin N) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij h
  · exact absurd hij.symm h
  · rfl

lemma injective_vec3 {a b t : Fin N} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    Function.Injective (![a, b, t] : Fin 3 → Fin N) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij hab
  · exact absurd hij hat
  · exact absurd hij.symm hab
  · rfl
  · exact absurd hij hbt
  · exact absurd hij.symm hat
  · exact absurd hij.symm hbt
  · rfl

/-- `X` on wire `t`. -/
def xC (t : Fin N) : Circuit Gate N :=
  [⟨Gate.X, wire t⟩]

/-- `CNOT` with control `s` and target `t`; no instruction if `s = t`. -/
def cnotC (s t : Fin N) : Circuit Gate N :=
  if h : s = t then [] else [⟨Gate.CNOT, ⟨![s, t], injective_vec2 h⟩⟩]

/-- Toffoli with controls `a`, `b` and target `t`; no instruction unless the wires are distinct. -/
def toffC (a b t : Fin N) : Circuit Gate N :=
  if h : a ≠ b ∧ a ≠ t ∧ b ≠ t then
    [⟨toffoli, ⟨![a, b, t], injective_vec3 h.1 h.2.1 h.2.2⟩⟩]
  else []

lemma act_xC (t : Fin N) (y : Qubits N) :
    act (Circuit.eval (fun _ s => s.mat) (xC t)) (ket y) =
      ket (Function.update y t (1 - y t)) := by
  rw [xC, Circuit.eval_cons, Circuit.eval_nil, one_mul]
  exact act_X_wire t y

lemma act_cnotC {s t : Fin N} (h : s ≠ t) (y : Qubits N) :
    act (Circuit.eval (fun _ s => s.mat) (cnotC s t)) (ket y) =
      ket (Function.update y t (y t + y s)) := by
  rw [cnotC, dite_eq_right h, Circuit.eval_cons, Circuit.eval_nil, one_mul]
  exact act_embed_update ⟨![s, t], injective_vec2 h⟩ 1 _ act_cnot_ket y

lemma act_toffC {a b t : Fin N} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (y : Qubits N) :
    act (Circuit.eval (fun _ s => s.mat) (toffC a b t)) (ket y) =
      ket (Function.update y t (y t + y a * y b)) := by
  rw [toffC, dite_eq_left ⟨hab, hat, hbt⟩, Circuit.eval_cons, Circuit.eval_nil, one_mul]
  exact act_embed_update ⟨![a, b, t], injective_vec3 hab hat hbt⟩ 2 _ act_toffoli_update y

lemma length_xC (t : Fin N) : (xC t).length = 1 := rfl

lemma length_cnotC_le (s t : Fin N) : (cnotC s t).length ≤ 1 := by
  unfold cnotC
  split <;> simp

lemma length_toffC_le (a b t : Fin N) : (toffC a b t).length ≤ 1 := by
  unfold toffC
  split <;> simp

lemma inGateSet_of_mem_xC {t : Fin N} {i : Instr Gate N} (hi : i ∈ xC t) : InGateSet i := by
  rw [xC, List.mem_singleton] at hi
  subst hi
  exact Or.inl rfl

lemma inGateSet_of_mem_cnotC {s t : Fin N} {i : Instr Gate N} (hi : i ∈ cnotC s t) :
    InGateSet i := by
  unfold cnotC at hi
  split at hi
  · simp at hi
  · rw [List.mem_singleton] at hi
    subst hi
    exact Or.inr (Or.inl rfl)

lemma inGateSet_of_mem_toffC {a b t : Fin N} {i : Instr Gate N} (hi : i ∈ toffC a b t) :
    InGateSet i := by
  unfold toffC at hi
  split at hi
  · rw [List.mem_singleton] at hi
    subst hi
    exact Or.inr (Or.inr rfl)
  · simp at hi

/-! ## One gate of a Boolean circuit, made reversible (Lin Lin Eq. (1.75)) -/

/-- The reversible version of one gate: `(x, y) ↦ (x, y ⊕ G(x))` (Lin Lin Eq. (1.75)), with the
gate's input nodes on the wires `ν` and `y` on the wire `t`. AND is a Toffoli gate; OR is
`a ⊕ b ⊕ ab`, a Toffoli and two CNOTs; NOT is `X` and a CNOT. When both inputs are the same
node, AND and OR are a copy, one CNOT. -/
def gadget {M : ℕ} (ν : Fin M → Fin N) (t : Fin N) : BoolGate M → Circuit Gate N
  | .and a b => if ν a = ν b then cnotC (ν a) t else toffC (ν a) (ν b) t
  | .or a b =>
    if ν a = ν b then cnotC (ν a) t
    else toffC (ν a) (ν b) t ++ cnotC (ν a) t ++ cnotC (ν b) t
  | .not a => xC t ++ cnotC (ν a) t

lemma act_append_ket (C₁ C₂ : Circuit Gate N) (y : Qubits N) :
    act (Circuit.eval (fun _ s => s.mat) (C₁ ++ C₂)) (ket y) =
      act (Circuit.eval (fun _ s => s.mat) C₂) (act (Circuit.eval (fun _ s => s.mat) C₁) (ket y)) := by
  rw [Circuit.eval_append, act_mul_apply]

/-- **Lin Lin Eq. (1.75) for one gate:** if the target `t` is none of the input wires, the
gadget XORs the gate's value into bit `t` and changes nothing else. -/
lemma act_gadget {M : ℕ} (ν : Fin M → Fin N) (t : Fin N) (ht : ∀ j, ν j ≠ t)
    (G : BoolGate M) (y : Qubits N) :
    act (Circuit.eval (fun _ s => s.mat) (gadget ν t G)) (ket y) =
      ket (Function.update y t (y t + G.eval (y ∘ ν))) := by
  cases G with
  | and a b =>
    show act (Circuit.eval _ (if ν a = ν b then cnotC (ν a) t else toffC (ν a) (ν b) t)) _ = _
    by_cases hab : ν a = ν b
    · rw [ite_eq_left hab, act_cnotC (ht a)]
      show _ = ket (Function.update y t (y t + min (y (ν a)) (y (ν b))))
      rw [hab, min_self]
    · rw [ite_eq_right hab, act_toffC hab (ht a) (ht b)]
      show _ = ket (Function.update y t (y t + min (y (ν a)) (y (ν b))))
      have h : ∀ u v : Fin 2, u * v = min u v := by decide
      rw [h]
  | or a b =>
    show act (Circuit.eval _ (if ν a = ν b then cnotC (ν a) t
      else toffC (ν a) (ν b) t ++ cnotC (ν a) t ++ cnotC (ν b) t)) _ = _
    by_cases hab : ν a = ν b
    · rw [ite_eq_left hab, act_cnotC (ht a)]
      show _ = ket (Function.update y t (y t + max (y (ν a)) (y (ν b))))
      rw [hab, max_self]
    · rw [ite_eq_right hab, act_append_ket, act_append_ket, act_toffC hab (ht a) (ht b),
        act_cnotC (ht a), act_cnotC (ht b)]
      show _ = ket (Function.update y t (y t + max (y (ν a)) (y (ν b))))
      simp only [Function.update_self, Function.update_of_ne (ht a), Function.update_of_ne (ht b),
        Function.update_idem]
      have h : ∀ c u v : Fin 2, c + u * v + u + v = c + max u v := by decide
      rw [h]
  | not a =>
    show act (Circuit.eval _ (xC t ++ cnotC (ν a) t)) _ = _
    rw [act_append_ket, act_xC, act_cnotC (ht a)]
    show _ = ket (Function.update y t (y t + (1 - y (ν a))))
    simp only [Function.update_self, Function.update_of_ne (ht a), Function.update_idem]
    have h : ∀ c u : Fin 2, 1 - c + u = c + (1 - u) := by decide
    rw [h]

lemma length_gadget_le {M : ℕ} (ν : Fin M → Fin N) (t : Fin N) (G : BoolGate M) :
    (gadget ν t G).length ≤ 3 := by
  cases G with
  | and a b =>
    show (if ν a = ν b then cnotC (ν a) t else toffC (ν a) (ν b) t).length ≤ 3
    split
    · exact (length_cnotC_le _ _).trans (by norm_num)
    · exact (length_toffC_le _ _ _).trans (by norm_num)
  | or a b =>
    show (if ν a = ν b then cnotC (ν a) t
      else toffC (ν a) (ν b) t ++ cnotC (ν a) t ++ cnotC (ν b) t).length ≤ 3
    split
    · exact (length_cnotC_le _ _).trans (by norm_num)
    · simp only [List.length_append]
      have h1 := length_toffC_le (ν a) (ν b) t
      have h2 := length_cnotC_le (ν a) t
      have h3 := length_cnotC_le (ν b) t
      omega
  | not a =>
    show (xC t ++ cnotC (ν a) t).length ≤ 3
    rw [List.length_append, length_xC]
    have h := length_cnotC_le (ν a) t
    omega

lemma inGateSet_of_mem_gadget {M : ℕ} (ν : Fin M → Fin N) (t : Fin N) (G : BoolGate M)
    {i : Instr Gate N} (hi : i ∈ gadget ν t G) : InGateSet i := by
  cases G with
  | and a b =>
    change i ∈ (if ν a = ν b then cnotC (ν a) t else toffC (ν a) (ν b) t) at hi
    split at hi
    · exact inGateSet_of_mem_cnotC hi
    · exact inGateSet_of_mem_toffC hi
  | or a b =>
    change i ∈ (if ν a = ν b then cnotC (ν a) t
      else toffC (ν a) (ν b) t ++ cnotC (ν a) t ++ cnotC (ν b) t) at hi
    split at hi
    · exact inGateSet_of_mem_cnotC hi
    · simp only [List.mem_append] at hi
      rcases hi with (hi | hi) | hi
      · exact inGateSet_of_mem_toffC hi
      · exact inGateSet_of_mem_cnotC hi
      · exact inGateSet_of_mem_cnotC hi
  | not a =>
    change i ∈ xC t ++ cnotC (ν a) t at hi
    rcases List.mem_append.1 hi with hi | hi
    · exact inGateSet_of_mem_xC hi
    · exact inGateSet_of_mem_cnotC hi

end

end QCertBench.ARITH
