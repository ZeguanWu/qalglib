import QCertBench.ARITH.Main

/-!
# ARITH: sanity checks of the statement

* **The model.** The gates `BoolGate.eval` have the truth tables of AND, OR and NOT; the Toffoli
  symbol is `ctrl (ctrl X)`; `InGateSet` rejects a Hadamard. A Boolean circuit for XOR evaluates
  as expected, and Boolean circuits with `g` gates and `m` outputs exist for every `n ≥ 1`.
* **Non-vacuity.** `ReversibleSimulation` has no hypotheses beyond the circuit, and its
  conclusion pins down the output register: for the XOR circuit it puts `a ⊕ b` on the output
  wire (`xor_output`).
* **Issue REV-1.** The bound as printed, `O(g)`, is false: `printedBound_false` refutes the
  statement with `C · g` in place of `C · (g + m)` (a circuit with no gates whose output is its
  input needs a gate).
* **Issue REV-2.** de Wolf §2.3's "consisting only of Toffoli gates" with `|0⟩` ancillas is false
  as printed: a circuit of Toffoli gates only maps `|0⋯0⟩` to itself (`toffoliOnly_fixes_zero`),
  so it cannot compute NOT with garbage either (`toffoliOnly_cannot_negate`).
-/

namespace QCertBench.ARITH

open QCertBench.CIRCUIT QCertBench.AA Matrix

noncomputable section

/-! ## The model -/

/-- AND, OR and NOT on bits. -/
example : ∀ a b : Fin 2,
    (BoolGate.and (0 : Fin 2) 1).eval ![a, b] = (if a = 1 ∧ b = 1 then 1 else 0) ∧
    (BoolGate.or (0 : Fin 2) 1).eval ![a, b] = (if a = 1 ∨ b = 1 then 1 else 0) ∧
    (BoolGate.not (0 : Fin 2)).eval ![a, b] = (if a = 1 then 0 else 1) := by
  decide

example : toffoli = Gate.ctrl (Gate.ctrl Gate.X) := rfl

/-- `InGateSet` is not trivial: a Hadamard is not in the gate set. -/
example : ¬ InGateSet (⟨Gate.H, wire 0⟩ : Instr Gate 1) := by
  rintro (h | h | h) <;> cases h

/-- XOR from AND, OR and NOT (four gates): node 2 is `x₀ ∨ x₁`, node 3 is `x₀ ∧ x₁`, node 4 is
`¬(x₀ ∧ x₁)`, node 5 is `(x₀ ∨ x₁) ∧ ¬(x₀ ∧ x₁)`, the output. -/
def xorCircuit : BoolCircuit 2 1 4 where
  gates :=
    ((((BoolGates.nil.snoc (.or ⟨0, by decide⟩ ⟨1, by decide⟩)).snoc
      (.and ⟨0, by decide⟩ ⟨1, by decide⟩)).snoc (.not ⟨3, by decide⟩)).snoc
      (.and ⟨2, by decide⟩ ⟨4, by decide⟩))
  out := fun _ => ⟨5, by decide⟩

lemma xorCircuit_eval : ∀ a b : Fin 2, xorCircuit.eval ![a, b] 0 = a + b := by
  decide

/-- Gates that negate input `0`, one after another. -/
def notChain (n : ℕ) (hn : 0 < n) : (g : ℕ) → BoolGates n g
  | 0 => .nil
  | g + 1 => (notChain n hn g).snoc (.not ⟨0, by omega⟩)

/-- Boolean circuits with `n ≥ 1` inputs, `m` outputs and `g` gates exist. (With no input there
is no node to start from: de Wolf's gates have no constants.) -/
example (n m g : ℕ) (hn : 0 < n) : Nonempty (BoolCircuit n m g) :=
  ⟨⟨notChain n hn g, fun _ => ⟨0, by omega⟩⟩⟩

/-! ## Non-vacuity: the conclusion fixes the output register -/

lemma ket_injective {N : ℕ} {y y' : Qubits N} (h : ket y = ket y') : y = y' := by
  have h' := congrArg (fun φ : State N => φ y') h
  simp only [ket_apply] at h'
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at h'
  simp at h'

/-- For the XOR circuit, the circuit given by `ReversibleSimulation` puts `a ⊕ b` on the output
wire, whatever its size and workspace. -/
theorem xor_output : ∀ a b : Fin 2, ∃ (w : ℕ) (R : Circuit Gate (2 + 1 + w)) (gar : Qubits w),
    (∀ i ∈ R, InGateSet i) ∧
    act (Circuit.eval (fun _ s => s.mat) R)
        (ket (Fin.append (Fin.append ![a, b] (0 : Qubits 1)) (0 : Qubits w))) =
      ket (Fin.append (Fin.append ![a, b] ![a + b]) gar) := by
  intro a b
  obtain ⟨_, h⟩ := reversible_simulation
  obtain ⟨w, R, gar, hR, -, hx⟩ := h 2 1 4 xorCircuit
  have hf : xorCircuit.eval ![a, b] = ![a + b] := by
    funext j
    fin_cases j
    exact xorCircuit_eval a b
  refine ⟨w, R, gar ![a, b], hR, (hx ![a, b]).trans ?_⟩
  rw [hf]

/-! ## Issue REV-1: the printed `O(g)` -/

/-- The block's bound as printed: `C · g` gates. -/
def PrintedBound : Prop :=
  ∃ C : ℕ, ∀ (n m g : ℕ) (c : BoolCircuit n m g),
    ∃ (w : ℕ) (R : Circuit Gate (n + m + w)) (garbage : Qubits n → Qubits w),
      (∀ i ∈ R, InGateSet i) ∧
      Circuit.size R ≤ C * g ∧
      ∀ x : Qubits n,
        act (Circuit.eval (fun _ s => s.mat) R)
            (ket (Fin.append (Fin.append x (0 : Qubits m)) (0 : Qubits w))) =
          ket (Fin.append (Fin.append x (c.eval x)) (garbage x))

/-- The circuit with one input, no gates, and the input as its output: `f(x) = x`. -/
def idCircuit : BoolCircuit 1 1 0 where
  gates := .nil
  out := fun _ => 0

/-- **REV-1.** `O(g)` is false: the identity has `g = 0`, but `|x⟩|0⟩ ↦ |x⟩|x⟩` needs a gate. -/
theorem printedBound_false : ¬ PrintedBound := by
  rintro ⟨C, h⟩
  obtain ⟨w, R, gar, -, hsize, hx⟩ := h 1 1 0 idCircuit
  have h0 : Circuit.size R ≤ 0 := by simpa using hsize
  have hR : R = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h0)
  have h1 := hx ![1]
  rw [hR, Circuit.eval_nil, act_one, one_apply_eq_self] at h1
  have h2 := congrFun (ket_injective h1) (Fin.castAdd w (Fin.natAdd 1 0))
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply] at h2
  have h3 : idCircuit.eval ![1] 0 = 1 := by decide
  rw [h3] at h2
  exact zero_ne_one h2

/-! ## Issue REV-2: only Toffoli gates, with `|0⟩` ancillas -/

/-- A circuit of Toffoli gates only maps `|0⋯0⟩` to itself. -/
theorem toffoliOnly_fixes_zero {N : ℕ} : ∀ R : Circuit Gate N,
    (∀ i ∈ R, (⟨i.arity, i.gate⟩ : Σ k, Gate k) = ⟨3, toffoli⟩) →
    act (Circuit.eval (fun _ s => s.mat) R) (ket 0) = ket 0
  | [], _ => by rw [Circuit.eval_nil, act_one, one_apply_eq_self]
  | i :: R, h => by
    have hi := h i (List.mem_cons.2 (Or.inl rfl))
    have hR : ∀ j ∈ R, (⟨j.arity, j.gate⟩ : Σ k, Gate k) = ⟨3, toffoli⟩ :=
      fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [Circuit.eval_cons, act_mul_apply]
    rcases i with @⟨a, G, w⟩
    cases hi
    show act (Circuit.eval _ R) (act (embed w toffoli.mat) (ket 0)) = _
    rw [act_embed_update w 2 _ act_toffoli_update]
    have h0 : Function.update (0 : Qubits N) (w 2)
        (((0 : Qubits N) ∘ w) 2 + ((0 : Qubits N) ∘ w) 0 * ((0 : Qubits N) ∘ w) 1) = 0 := by
      funext j
      by_cases hj : j = w 2 <;> simp [hj]
    rw [h0]
    exact toffoliOnly_fixes_zero R hR

/-- The circuit with one input and one NOT gate: `f(x) = 1 - x`. -/
def notCircuit : BoolCircuit 1 1 1 where
  gates := BoolGates.nil.snoc (.not 0)
  out := fun _ => 1

/-- **REV-2.** No circuit of Toffoli gates only maps `|x⟩|0⟩|0⟩` to `|x⟩|¬x⟩|garbage(x)⟩`, for any
workspace and garbage: at `x = 0` it would map `|0⋯0⟩` to a label with output bit `1`. -/
theorem toffoliOnly_cannot_negate (w : ℕ) (R : Circuit Gate (1 + 1 + w))
    (hR : ∀ i ∈ R, (⟨i.arity, i.gate⟩ : Σ k, Gate k) = ⟨3, toffoli⟩)
    (gar : Qubits 1 → Qubits w) :
    ¬ ∀ x : Qubits 1,
      act (Circuit.eval (fun _ s => s.mat) R)
          (ket (Fin.append (Fin.append x (0 : Qubits 1)) (0 : Qubits w))) =
        ket (Fin.append (Fin.append x (notCircuit.eval x)) (gar x)) := by
  intro h
  have h0 := h 0
  have hzero : (Fin.append (Fin.append (0 : Qubits 1) (0 : Qubits 1)) (0 : Qubits w)) = 0 := by
    funext j
    induction j using Fin.addCases with
    | left j' =>
      induction j' using Fin.addCases with
      | left i => rw [Fin.append_left, Fin.append_left]; rfl
      | right i => rw [Fin.append_left, Fin.append_right]; rfl
    | right k => rw [Fin.append_right]; rfl
  rw [hzero, toffoliOnly_fixes_zero R hR] at h0
  have h2 := congrFun (ket_injective h0) (Fin.castAdd w (Fin.natAdd 1 0))
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply] at h2
  have h3 : notCircuit.eval 0 0 = 1 := by decide
  rw [h3] at h2
  exact zero_ne_one h2

end

end QCertBench.ARITH
