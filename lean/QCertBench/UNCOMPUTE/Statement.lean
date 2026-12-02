import QCertBench.ARITH.Statement
import QCertBench.AA.Query

/-!
# UNCOMPUTE: uncomputation, Bennett's trick (statement)

Item `UNCOMPUTE` (`items/UNCOMPUTE/ITEM.md`), library block `uncompute`: "After
`|x⟩|0⟩|0⟩ ↦ |x⟩|g(x)⟩|f(x)⟩`, use `f(x)` (copy it, or let it control a rotation), then run the
computation backwards so the work register returns to `|0⟩`." This file defines the programs and
states the item's claims; it proves nothing. `QCertBench.UNCOMPUTE.Main` states
`statement : Statement`.

## Sources

Formulas were checked against rendered PDF pages on 2026-10-28.
* L. Lin, *Lecture Notes on Quantum Algorithms for Scientific Computation*, arXiv:2201.08309v1
  (library source `LL`): §1.7, Eqs. (1.76)–(1.83), Figure 1.2 and Remark 1.15 (pp. 21–22),
  uncomputation of `U_f : |0^w⟩|0^m⟩|x⟩ ↦ |g(x)⟩|f(x)⟩|x⟩`; §4.3.1, Figure 4.1 and
  Eq. (4.42) (pp. 59–60), and §4.3.2, Figure 4.2 and Eq. (4.53) (pp. 61–62), uncomputation
  around a controlled rotation.
* D. Dervovic et al., *Quantum linear systems algorithms: a primer*, arXiv:1802.08227v1 (library
  source `DHM`): §2.8, "the uncompute trick", with its error version, Eqs. (59)–(60)
  (pp. 22–23).
* A. W. Harrow, A. Hassidim, S. Lloyd, arXiv:0811.3171v3 (library source `HHL`): main text p. 2
  ("we now undo the phase estimation to uncompute the `λ̃_k`") and Appendix A, step 5 ("Reverse
  steps 1-3, uncomputing any garbage produced along the way").
* R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (library source `dW`):
  §7.4 (p. 58), `U_φ`, a gate on the result, then `U_φ^{-1}` to "clean up" the workspace.
* M. A. Nielsen, I. L. Chuang, 10th anniversary edition, §3.2.5 (library source `NC`): no copy
  was available, so nothing here was checked against it.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Black boxes.** The computation `U_f` that is uncomputed is a black box of the query model
  of item `AA` (`QCertBench.Query`): a universally quantified unitary with a stated action on
  the inputs whose work and output registers are `|0⟩`. The programs call it once forward and
  once inverted, as the sources do ("`U_f^{-1} = U_f†`"); it has no controlled access.
* **Registers of the copy form** (`copyProgram`): input (`n` wires), output (`m`), work (`w`),
  and the extra `m`-qubit ancilla of Lin Lin (1.78), in that order: de Wolf §7.4's
  `|i, 0, 0⟩ ↦ |i, φ(i), w_i⟩` and item `ARITH`'s order, with the ancilla appended as Dervovic
  appends it. Lin Lin writes the same registers in the reverse order.
* **The copy and the swap** are Lin Lin's multi-qubit CNOT and SWAP of Figure 1.2: one CNOT and
  one SWAP from output wire `j` to ancilla wire `j`, for each `j`, as elementary gates of item
  `CIRCUIT` (`Gate.CNOT`, `Gate.SWAP`).
* **Controlled use** (`useProgram`): a second black box applies `V_z` to a target register when
  the result register holds `|z⟩`, and changes nothing else (block: "let it control a rotation";
  Lin Lin Figures 4.1–4.2; HHL step 4). Registers: result (`r` wires), the rest of the
  computation's register (`w`), target (`t`).
* **Bennett's construction** (`GarbageFreeSimulation`) is stated on item `ARITH`'s Boolean
  circuits, with `X`, `CNOT` and Toffoli gates (`InGateSet`) counted by `Circuit.size`, and the
  output register in the XOR form of Lin Lin (1.83).
-/

namespace QCertBench.UNCOMPUTE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.ARITH Matrix
open scoped InnerProductSpace

noncomputable section

/-! ## The copy form (Lin Lin §1.7, Figure 1.2; Dervovic §2.8) -/

/-- Wire `j` of the output register, in the register input (`n`), output (`m`), work (`w`),
ancilla (`m`). -/
def outWire (n m w : ℕ) (j : Fin m) : Fin (n + m + w + m) :=
  Fin.castAdd m (Fin.castAdd w (Fin.natAdd n j))

/-- Wire `j` of the ancilla register. -/
def ancWire (n m w : ℕ) (j : Fin m) : Fin (n + m + w + m) :=
  Fin.natAdd (n + m + w) j

/-- Output wire `j`, then ancilla wire `j`: the two wires of the `j`-th CNOT and SWAP. -/
def pairWires (n m w : ℕ) (j : Fin m) : Fin 2 ↪ Fin (n + m + w + m) :=
  ⟨![outWire n m w j, ancWire n m w j], by
    have hne : outWire n m w j ≠ ancWire n m w j := by
      intro h
      have h' := congrArg Fin.val h
      simp only [outWire, ancWire, Fin.val_castAdd, Fin.val_natAdd] at h'
      omega
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hne
    · exact absurd hab.symm hne
    · rfl⟩

/-- Lin Lin's multi-qubit CNOT "controlled on the output register" (1.78): for each `j`, a CNOT
with control output wire `j` and target ancilla wire `j`. -/
def copyLayer (n m w : ℕ) : Circuit Gate (n + m + w + m) :=
  (List.finRange m).map fun j => ⟨Gate.CNOT, pairWires n m w j⟩

/-- Lin Lin's multi-qubit SWAP of the ancilla and output registers (1.80): a SWAP of output wire
`j` and ancilla wire `j`, for each `j`. -/
def swapLayer (n m w : ℕ) : Circuit Gate (n + m + w + m) :=
  (List.finRange m).map fun j => ⟨Gate.SWAP, pairWires n m w j⟩

/-- The access to `U_f`: the box and its inverse, no controlled version. -/
def invAccess : Access :=
  ⟨true, false⟩

/-- Programs on the four registers that may call `U_f`, a box on the first `n + m + w` wires. -/
abbrev CopyProgram (n m w : ℕ) : Type :=
  Program Unit (fun _ => n + m + w) (fun _ => invAccess) (n + m + w + m)

/-- Call `U_f` on input, output and work. -/
def callU (n m w : ℕ) :
    Instr (QSym Unit (fun _ => n + m + w) (fun _ => invAccess)) (n + m + w + m) :=
  ⟨Sum.inr ⟨(), .fwd⟩, Fin.castAddEmb m⟩

/-- Call `U_f†` on input, output and work. -/
def callUinv (n m w : ℕ) :
    Instr (QSym Unit (fun _ => n + m + w) (fun _ => invAccess)) (n + m + w + m) :=
  ⟨Sum.inr ⟨(), .inv rfl⟩, Fin.castAddEmb m⟩

/-- **Uncomputation** (Lin Lin Figure 1.2; Dervovic §2.8), in time order: `U_f`, the copy
`copyLayer`, `U_f†`, the swap `swapLayer`. -/
def copyProgram (n m w : ℕ) : CopyProgram n m w :=
  [callU n m w] ++ Program.ofCircuit (copyLayer n m w) ++ [callUinv n m w] ++
    Program.ofCircuit (swapLayer n m w)

/-! ## The controlled use (block `uncompute`; Lin Lin Figures 4.1–4.2; HHL step 4–5) -/

/-- The two black boxes of the controlled use: `comp` computes the value, `use` uses it. -/
inductive UseBox
  /-- The computation `U`, on result and rest. -/
  | comp
  /-- The use of the result, on all wires. -/
  | use
  deriving DecidableEq

/-- The sizes of the boxes: `U` acts on the result (`r` wires) and the rest (`w`), the use on all
`r + w + t` wires. -/
def useSize (r w t : ℕ) : UseBox → ℕ
  | .comp => r + w
  | .use => r + w + t

/-- The access to the boxes: `U` and its inverse; the use forward only. -/
def useAccess : UseBox → Access
  | .comp => ⟨true, false⟩
  | .use => ⟨false, false⟩

/-- The boxes' unitaries. -/
def useBoxes (r w t : ℕ) (U : Op (r + w)) (CV : Op (r + w + t)) : ∀ i, Op (useSize r w t i)
  | .comp => U
  | .use => CV

/-- Programs on result, rest and target that may call `U` and the use. -/
abbrev UseProgram (r w t : ℕ) : Type :=
  Program UseBox (useSize r w t) useAccess (r + w + t)

/-- **Uncomputation around a controlled use**, in time order: `U` on result and rest, the use,
`U†` on result and rest. -/
def useProgram (r w t : ℕ) : UseProgram r w t :=
  [⟨Sum.inr ⟨.comp, .fwd⟩, Fin.castAddEmb t⟩, ⟨Sum.inr ⟨.use, .fwd⟩, Function.Embedding.refl _⟩,
    ⟨Sum.inr ⟨.comp, .inv rfl⟩, Fin.castAddEmb t⟩]

/-! ## Claims -/

/-- **Uncomputation with a copy** (Lin Lin (1.77)–(1.81), Figure 1.2; Dervovic §2.8). The
program calls `U_f` once and `U_f†` once, and has `2m` more instructions (`m` CNOTs and `m`
SWAPs). If `U_f` is unitary and maps `|x⟩|0⟩|0⟩` to `|x⟩|f(x)⟩|γ_x⟩` for every input `x`, with any
garbage state `γ_x` of the work register, then the program maps `|x⟩|0⟩|0⟩|0⟩` to
`|x⟩|f(x)⟩|0⟩|0⟩`: work and ancilla are returned to `|0⟩` (Lin Lin (1.81)). On the subspace where
output, work and ancilla start in `|0⟩` it acts on every input state `ψ` as
`ψ ↦ ∑ₓ ψₓ |x⟩|f(x)⟩`, with work and ancilla in `|0⟩` (issue HI5; Lin Lin (1.82)). -/
def UncomputeCopy : Prop :=
  ∀ n m w : ℕ,
    (copyProgram n m w).calls () Call.fwd = 1 ∧ (copyProgram n m w).calls () Call.inv = 1 ∧
    (copyProgram n m w).queries = 2 ∧ Circuit.size (copyProgram n m w) = 2 * m + 2 ∧
    ∀ (U : Op (n + m + w)) (f : Qubits n → Qubits m) (γ : Qubits n → State w),
      U ∈ unitaryGroup (Qubits (n + m + w)) ℂ →
      (∀ x : Qubits n, act U (ket (Fin.append (Fin.append x (0 : Qubits m)) (0 : Qubits w))) =
        tensor (ket (Fin.append x (f x))) (γ x)) →
      (∀ x : Qubits n,
        (copyProgram n m w).run (fun _ => U)
            (ket (Fin.append (Fin.append (Fin.append x (0 : Qubits m)) (0 : Qubits w))
              (0 : Qubits m))) =
          ket (Fin.append (Fin.append (Fin.append x (f x)) (0 : Qubits w)) (0 : Qubits m))) ∧
      ∀ ψ : State n,
        (copyProgram n m w).run (fun _ => U)
            (tensor (tensor (tensor ψ (ket (0 : Qubits m))) (ket (0 : Qubits w)))
              (ket (0 : Qubits m))) =
          tensor (tensor (∑ x, ψ x • ket (Fin.append x (f x))) (ket (0 : Qubits w)))
            (ket (0 : Qubits m))

/-- **Uncomputation of an imperfect `U_f`** (Dervovic §2.8, Eqs. (59)–(60)). If `U_f` is
unitary and maps `|x⟩|0⟩|0⟩` to `∑_y α_y |x⟩|f_y⟩|y⟩` (work label `y`, output `f_y`), and the
outputs equal to `z` carry weight `∑_{y : f_y = z} |α_y|² = 1 − ε`, then the state the program
leaves has inner product `1 − ε` with the ideal state `|x⟩|z⟩|0⟩|0⟩`. -/
def UncomputeError : Prop :=
  ∀ (n m w : ℕ) (U : Op (n + m + w)), U ∈ unitaryGroup (Qubits (n + m + w)) ℂ →
    ∀ (x : Qubits n) (α : Qubits w → ℂ) (fy : Qubits w → Qubits m) (z : Qubits m) (ε : ℝ),
      act U (ket (Fin.append (Fin.append x (0 : Qubits m)) (0 : Qubits w))) =
        ∑ y, α y • ket (Fin.append (Fin.append x (fy y)) y) →
      ∑ y ∈ Finset.univ.filter (fun y => fy y = z), ‖α y‖ ^ 2 = 1 - ε →
      ⟪ket (Fin.append (Fin.append (Fin.append x z) (0 : Qubits w)) (0 : Qubits m)),
        (copyProgram n m w).run (fun _ => U)
          (ket (Fin.append (Fin.append (Fin.append x (0 : Qubits m)) (0 : Qubits w))
            (0 : Qubits m)))⟫_ℂ =
        ((1 - ε : ℝ) : ℂ)

/-- **Uncomputation around a controlled use** (block `uncompute`: "let it control a rotation";
Lin Lin Figures 4.1–4.2, Eqs. (4.42), (4.53); HHL p. 2 and Appendix A steps 4–5). The program
calls `U` once, the use once and `U†` once. If `U` is unitary and maps the state `s` to
`|z⟩ ⊗ γ` (result `z`, any state `γ` of the rest), and the use is a unitary that applies `V_z` to
the target whenever the result register holds `|z⟩`, and changes nothing else, then the program
maps `s ⊗ τ` to `s ⊗ V_z τ` for every target state `τ`. On a superposition `∑ⱼ βⱼ sⱼ` of such
states, with results `zⱼ` that differ between the terms, it maps `(∑ⱼ βⱼ sⱼ) ⊗ τ` to
`∑ⱼ βⱼ sⱼ ⊗ V_{zⱼ} τ` (Lin Lin (4.42); HHL p. 2). -/
def UncomputeControlled : Prop :=
  ∀ r w t : ℕ,
    (useProgram r w t).calls .comp Call.fwd = 1 ∧ (useProgram r w t).calls .comp Call.inv = 1 ∧
    (useProgram r w t).calls .use Call.fwd = 1 ∧ (useProgram r w t).queries = 3 ∧
    ∀ (U : Op (r + w)) (CV : Op (r + w + t)) (V : Qubits r → Op t),
      U ∈ unitaryGroup (Qubits (r + w)) ℂ → CV ∈ unitaryGroup (Qubits (r + w + t)) ℂ →
      (∀ (z : Qubits r) (γ : State w) (τ : State t),
        act CV (tensor (tensor (ket z) γ) τ) = tensor (tensor (ket z) γ) (act (V z) τ)) →
      (∀ (s : State (r + w)) (z : Qubits r) (γ : State w), act U s = tensor (ket z) γ →
        ∀ τ : State t,
          (useProgram r w t).run (useBoxes r w t U CV) (tensor s τ) = tensor s (act (V z) τ)) ∧
      ∀ (J : Type) [Fintype J] (β : J → ℂ) (s : J → State (r + w)) (z : J → Qubits r)
        (γ : J → State w), (∀ j, act U (s j) = tensor (ket (z j)) (γ j)) →
        ∀ τ : State t,
          (useProgram r w t).run (useBoxes r w t U CV) (tensor (∑ j, β j • s j) τ) =
            ∑ j, β j • tensor (s j) (act (V (z j)) τ)

/-- **Bennett's construction: garbage-free reversible computation** (Lin Lin §1.7: "Using the
technique of uncomputation, if the map `x ↦ f(x)` can be efficiently implemented on a classical
computer, then we can implement this map efficiently on a quantum computer as well", Eqs. (1.81)
and (1.83); library edge `uncompute` → `arith`). There is a constant `C` such that every Boolean
circuit with `n` inputs, `m` outputs and `g` gates (item `ARITH`) has a circuit `R` of Toffoli,
CNOT and `X` gates with at most `C · (g + m)` gates, on input, output and a workspace of some
`w` qubits, that maps `|x⟩|y⟩|0⟩` to `|x⟩|y ⊕ f(x)⟩|0⟩` for every input `x` and every `y`, where
`f` is the function the circuit computes: the workspace starts and ends in `|0⟩`. -/
def GarbageFreeSimulation : Prop :=
  ∃ C : ℕ, ∀ (n m g : ℕ) (c : BoolCircuit n m g),
    ∃ (w : ℕ) (R : Circuit Gate (n + m + w)),
      (∀ i ∈ R, InGateSet i) ∧
      Circuit.size R ≤ C * (g + m) ∧
      ∀ (x : Qubits n) (y : Qubits m),
        act (Circuit.eval (fun _ s => s.mat) R)
            (ket (Fin.append (Fin.append x y) (0 : Qubits w))) =
          ket (Fin.append (Fin.append x (y + c.eval x)) (0 : Qubits w))

/-- The statement of item `UNCOMPUTE`. -/
def Statement : Prop :=
  UncomputeCopy ∧ UncomputeError ∧ UncomputeControlled ∧ GarbageFreeSimulation

end

end QCertBench.UNCOMPUTE
