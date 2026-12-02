import QCertBench.EIGFILTER.Statement
import QCertBench.CIRCUIT.Main
import QCertBench.AE.Program
import QCertBench.QEVT.Branch
import QCertBench.QUBITIZATION.Basic

/-!
# EIGFILTER: circuits inside circuits, and regrouped registers

* `subst f C`: every instruction of `C` replaced by the circuit `f` gives for its symbol, on the same wires.
  `eval_subst`: its operator is `C`'s with each symbol read as the operator of its circuit; `count_subst`,
  `size_subst`: its counts are the sums over the instructions.
* `assocEmb a b s`: the wires of `a + (b + s)` qubits as those of `(a + b) + s` qubits, in the same order.
  `block_embed_assoc`: the block over the first `a + b` qubits of an operator placed through it is the
  matrix of `⟨0^a| ⊗ ⟨0^b y| · |0^a⟩ ⊗ |0^b y'⟩`.
* `act_first`: a one-qubit gate on the first wire acts as `M ⊗ I`; `act_op1_ket`.
-/

namespace QCertBench.EIGFILTER

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open QCertBench.QEVT (ketZ inner_ket_act)
open scoped InnerProductSpace Kronecker

noncomputable section

/-! ### Substitution -/

section Subst

variable {G G' : ℕ → Type}

/-- Replace every instruction of `C` by the circuit `f` gives for its symbol, on the instruction's wires. -/
def subst (f : ∀ k, G k → Circuit G' k) {n : ℕ} (C : Circuit G n) : Circuit G' n :=
  C.flatMap fun i => Circuit.mapWires i.wires (f i.arity i.gate)

theorem subst_cons (f : ∀ k, G k → Circuit G' k) {n : ℕ} (i : Instr G n) (C : Circuit G n) :
    subst f (i :: C) = Circuit.mapWires i.wires (f i.arity i.gate) ++ subst f C := by
  simp [subst, List.flatMap_cons]

theorem eval_subst (I' : ∀ k, G' k → Op k) (f : ∀ k, G k → Circuit G' k) {n : ℕ} (C : Circuit G n) :
    Circuit.eval I' (subst f C) = Circuit.eval (fun k g => Circuit.eval I' (f k g)) C := by
  induction C with
  | nil => rfl
  | cons i C ih =>
    rw [subst_cons, Circuit.eval_append, ih, AE.eval_mapWires, Circuit.eval_cons]
    rfl

theorem count_subst (p : ∀ k, G' k → Bool) (f : ∀ k, G k → Circuit G' k) {n : ℕ} (C : Circuit G n) :
    Circuit.count p (subst f C) = (C.map fun i => Circuit.count p (f i.arity i.gate)).sum := by
  induction C with
  | nil => rfl
  | cons i C ih =>
    rw [subst_cons, List.map_cons, List.sum_cons, ← ih, Circuit.count, List.countP_append, ← Circuit.count,
      ← Circuit.count, AE.count_mapWires]

theorem size_subst (f : ∀ k, G k → Circuit G' k) {n : ℕ} (C : Circuit G n) :
    Circuit.size (subst f C) = (C.map fun i => Circuit.size (f i.arity i.gate)).sum := by
  induction C with
  | nil => rfl
  | cons i C ih =>
    rw [subst_cons, List.map_cons, List.sum_cons, ← ih, Circuit.size, List.length_append, Circuit.mapWires,
      List.length_map]
    rfl

end Subst

/-! ### Regrouped registers -/

/-- The wires of `a + (b + s)` qubits as those of `(a + b) + s` qubits, in the same order. -/
def assocEmb (a b s : ℕ) : Fin (a + (b + s)) ↪ Fin (a + b + s) :=
  (finCongr (Nat.add_assoc a b s).symm).toEmbedding

theorem assocEmb_val {a b s : ℕ} (i : Fin (a + (b + s))) : ((assocEmb a b s i : Fin _) : ℕ) = i := rfl

/-- The label `0^{a+b} y` read on `a + (b + s)` qubits. -/
theorem append_comp_assocEmb (a b s : ℕ) (y : Qubits s) :
    (Fin.append (0 : Qubits (a + b)) y) ∘ assocEmb a b s =
      Fin.append (0 : Qubits a) (Fin.append (0 : Qubits b) y) := by
  funext i
  simp only [Function.comp_apply]
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · have h : assocEmb a b s (Fin.castAdd (b + s) j) = Fin.castAdd s (Fin.castAdd b j) :=
      Fin.ext (by rw [assocEmb_val]; simp)
    rw [h, Fin.append_left, Fin.append_left]
    rfl
  · refine Fin.addCases (fun t => ?_) (fun u => ?_) k
    · have h : assocEmb a b s (Fin.natAdd a (Fin.castAdd s t)) = Fin.castAdd s (Fin.natAdd a t) :=
        Fin.ext (by rw [assocEmb_val]; simp)
      rw [h, Fin.append_left, Fin.append_right, Fin.append_left]
      rfl
    · have h : assocEmb a b s (Fin.natAdd a (Fin.natAdd b u)) = Fin.natAdd (a + b) u :=
        Fin.ext (by rw [assocEmb_val]; simp; omega)
      rw [h, Fin.append_right, Fin.append_right, Fin.append_right]

theorem agree_assocEmb (a b s : ℕ) (x x' : Qubits (a + b + s)) : Agree (assocEmb a b s) x x' := by
  intro j hj
  exact absurd (hj ⟨j, by have := j.isLt; omega⟩) (by intro h; exact h (Fin.ext rfl))

theorem zero_qubits_one : (0 : Qubits 1) = ![0] := by
  funext i
  fin_cases i
  rfl

/-- **The block of a regrouped operator**: over the first `a + b` qubits, entry `(y, y')` is
`⟨0^a ⊗ 0^b y|M|0^a ⊗ 0^b y'⟩`. -/
theorem block_embed_assoc {a b s : ℕ} (M : Op (a + (b + s))) (y y' : Qubits s) :
    block (embed (assocEmb a b s) M) y y' =
      ⟪tensor (ket (0 : Qubits a)) (ketZ y : State (b + s)),
        act M (tensor (ket (0 : Qubits a)) (ketZ y' : State (b + s)))⟫_ℂ := by
  rw [block_apply, embed_apply, ite_eq_left (agree_assocEmb _ _ _ _ _), append_comp_assocEmb,
    append_comp_assocEmb, ketZ, ketZ, tensor_ket, tensor_ket, inner_ket_act]

/-! ### One-qubit gates on the first wire -/

theorem act_first {n : ℕ} (M : Op 1) (u : State 1) (w : State n) :
    act (embed (Fin.castAddEmb n) M) (tensor u w) = tensor (act M u) w := by
  rw [embed_castAddEmb, act_reindex_kronecker, act_one]
  rfl

theorem act_op1_ket (M : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 2) :
    act (op1 M) (ket ![c]) = M 0 c • ket ![0] + M 1 c • ket ![1] := by
  ext x
  obtain ⟨b, rfl⟩ : ∃ b, x = ![b] := ⟨x 0, qubits1_eq x⟩
  rw [act_ket]
  fin_cases b <;> simp [op1_apply, ket_apply]

theorem inner_ket0_op1 (M : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 2) :
    ⟪(ket ![0] : State 1), act (op1 M) (ket ![c])⟫_ℂ = M 0 c := by
  rw [inner_ket_act, op1_apply]

end

end QCertBench.EIGFILTER
