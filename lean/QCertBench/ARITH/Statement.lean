import QCertBench.CIRCUIT.Model

/-!
# ARITH: reversible computation (statement)

Item `ARITH` (`items/ARITH/ITEM.md`), library block `arith`: "A classical function computed with
`g` gates has a reversible circuit `|x⟩|0⟩ ↦ |x⟩|f(x)⟩` (plus garbage) of size `O(g)`, built from
Toffoli, CNOT and `X` gates." This file defines the classical circuit model and states the
item's claims; it proves nothing. `QCertBench.ARITH.Main` states `statement : Statement`.

## Sources

Formulas were checked against rendered PDF pages on 2026-10-28.
* R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (library source `dW`):
  §2.1.1 (p. 13, Boolean circuits), §2.1.2 (p. 14, the Toffoli gate "is complete for classical
  reversible computation"), §2.3 (p. 16), §7.4 (p. 58, `|i, 0, 0⟩ ↦ |i, φ(i), w_i⟩` with the
  workspace in the third register).
* L. Lin, *Lecture Notes on Quantum Algorithms for Scientific Computation*, arXiv:2201.08309v1
  (library source `LL`): §1.7 (p. 21), Eq. (1.75) `(x, y) ↦ (x, y ⊕ f(x))` for one gate, "the key
  idea is to store all intermediate steps", and Eq. (1.77), the garbage form.
* M. A. Nielsen, I. L. Chuang, 10th anniversary edition, §3.2.5 (library source `NC`): no copy
  was available, so nothing here was checked against it.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Classical circuits** (de Wolf §2.1.1): a finite directed acyclic graph with `n` input nodes,
  internal AND, OR and NOT gates, and designated output nodes. It is written in a topological
  order (`BoolGates`): node `n + k` is gate `k`, and it reads earlier nodes only. AND and OR read
  two nodes, NOT one; a node may feed any number of gates; an output node may be any node, an
  input included. Bits are `Fin 2`, as in CIRCUIT's labels. The size is the number of gates `g`.
* **Reversible circuits** are CIRCUIT circuits over the elementary gates (`Circuit Gate`) whose
  instructions all apply `X`, `CNOT = ctrl X` or the Toffoli gate `ctrl CNOT` (`InGateSet`).
  Their gate count is CIRCUIT's `Circuit.size`, which charges 1 per instruction (CIRCUIT review
  note N1), so with this gate set it counts Toffoli, CNOT and `X` gates, the block's unit.
* **Registers.** The reversible circuit acts on input, output and workspace registers in that
  order, as de Wolf §7.4 writes `|i, 0, 0⟩ ↦ |i, φ(i), w_i⟩`. Output and workspace start in
  `|0⟩`; the workspace ends in a garbage state `|garbage(x)⟩` that depends on `x` only.
* **Big-O** is an explicit constant `C`, chosen before everything else (AGENTS.md §4). The bound
  is `C · (g + m)`: the printed `O(g)` is false when outputs are input nodes (issue REV-1 in
  `ITEM.md`; `QCertBench.ARITH.Sanity` proves the counterexample).
-/

namespace QCertBench.ARITH

open QCertBench.CIRCUIT

noncomputable section

/-! ## Boolean circuits (de Wolf §2.1.1) -/

/-- A gate of a Boolean circuit whose inputs are among the nodes `0, …, N - 1`: the AND or the
OR of two nodes, or the NOT of one node (de Wolf §2.1.1). -/
inductive BoolGate (N : ℕ) : Type
  /-- AND of two nodes. -/
  | and (a b : Fin N)
  /-- OR of two nodes. -/
  | or (a b : Fin N)
  /-- NOT of a node. -/
  | not (a : Fin N)

/-- The value of a gate when the nodes hold the bits `v`: on `{0, 1}`, AND is `min`, OR is `max`
and NOT is `1 - a`. -/
def BoolGate.eval {N : ℕ} : BoolGate N → (Fin N → Fin 2) → Fin 2
  | .and a b, v => min (v a) (v b)
  | .or a b, v => max (v a) (v b)
  | .not a, v => 1 - v a

/-- The gates of a Boolean circuit with `n` input nodes, in a topological order of its graph:
`BoolGates n g` lists `g` gates, and gate `k` (node `n + k`) reads only nodes `< n + k`. -/
inductive BoolGates (n : ℕ) : ℕ → Type
  /-- No gates. -/
  | nil : BoolGates n 0
  /-- The gates `gs`, then one more gate, which reads the nodes `0, …, n + g - 1`. -/
  | snoc {g : ℕ} (gs : BoolGates n g) (gate : BoolGate (n + g)) : BoolGates n (g + 1)

/-- The bits of all nodes on the input `x`: the input nodes `0, …, n - 1` hold `x`, and node
`n + k` holds the value of gate `k`. -/
def BoolGates.values {n : ℕ} : {g : ℕ} → BoolGates n g → Qubits n → Fin (n + g) → Fin 2
  | _, .nil, x => x
  | _, .snoc gs gate, x =>
    @Fin.snoc _ (fun _ => Fin 2) (gs.values x) (gate.eval (gs.values x))

/-- A Boolean circuit with `n` inputs, `m` outputs and `g` gates (de Wolf §2.1.1): its gates in
a topological order, and its designated output nodes. -/
structure BoolCircuit (n m g : ℕ) where
  /-- The gates. -/
  gates : BoolGates n g
  /-- The output nodes: output `j` is the bit of node `out j`. -/
  out : Fin m → Fin (n + g)

/-- The function `f : {0,1}^n → {0,1}^m` that the circuit computes: "the output nodes get the
right value `f(x)`" (de Wolf §2.1.1). -/
def BoolCircuit.eval {n m g : ℕ} (c : BoolCircuit n m g) (x : Qubits n) : Qubits m :=
  fun j => c.gates.values x (c.out j)

/-! ## The gate set: `X`, `CNOT` and Toffoli -/

/-- The Toffoli gate, controlled-controlled-NOT (de Wolf §2.1.2): `ctrl (ctrl X)`, with the
controls on its first two wires and the target on the third. -/
abbrev toffoli : Gate 3 := Gate.ctrl Gate.CNOT

/-- The instruction applies `X`, `CNOT` or the Toffoli gate. -/
def InGateSet {N : ℕ} (i : Instr Gate N) : Prop :=
  (⟨i.arity, i.gate⟩ : Σ k, Gate k) = ⟨1, Gate.X⟩ ∨
    (⟨i.arity, i.gate⟩ : Σ k, Gate k) = ⟨2, Gate.CNOT⟩ ∨
    (⟨i.arity, i.gate⟩ : Σ k, Gate k) = ⟨3, toffoli⟩

/-! ## Claims -/

/-- **The Toffoli gate** (de Wolf §2.1.2, p. 14): it "negates the third bit of its input if both
of the first two bits are 1", `|a, b, c⟩ ↦ |a, b, c ⊕ ab⟩`; with the third ingoing wire fixed to
`0` it computes AND, and with the first two fixed to `1` it computes NOT. In `Fin 2`, `c + ab` is
`c ⊕ ab`. -/
def ToffoliGate : Prop :=
  (∀ a b c : Fin 2, act toffoli.mat (ket ![a, b, c]) = ket ![a, b, c + a * b]) ∧
    (∀ a b : Fin 2, act toffoli.mat (ket ![a, b, 0]) = ket ![a, b, min a b]) ∧
    (∀ c : Fin 2, act toffoli.mat (ket ![1, 1, c]) = ket ![1, 1, 1 - c])

/-- **Block `arith`: reversible simulation of classical circuits** (de Wolf §2.1.2; Lin Lin §1.7,
Eqs. (1.75), (1.77); de Wolf §7.4). There is a constant `C` such that every Boolean circuit with
`n` inputs, `m` outputs and `g` gates has a reversible circuit `R` of Toffoli, CNOT and `X` gates
with at most `C · (g + m)` gates, on an input register, an output register and a workspace of
some `w` qubits, and a garbage function, such that `R` maps `|x⟩|0⟩|0⟩` to
`|x⟩|f(x)⟩|garbage(x)⟩` for every input `x`, where `f` is the function the circuit computes. -/
def ReversibleSimulation : Prop :=
  ∃ C : ℕ, ∀ (n m g : ℕ) (c : BoolCircuit n m g),
    ∃ (w : ℕ) (R : Circuit Gate (n + m + w)) (garbage : Qubits n → Qubits w),
      (∀ i ∈ R, InGateSet i) ∧
      Circuit.size R ≤ C * (g + m) ∧
      ∀ x : Qubits n,
        act (Circuit.eval (fun _ s => s.mat) R)
            (ket (Fin.append (Fin.append x (0 : Qubits m)) (0 : Qubits w))) =
          ket (Fin.append (Fin.append x (c.eval x)) (garbage x))

/-- The statement of item `ARITH`. -/
def Statement : Prop :=
  ToffoliGate ∧ ReversibleSimulation

end

end QCertBench.ARITH
