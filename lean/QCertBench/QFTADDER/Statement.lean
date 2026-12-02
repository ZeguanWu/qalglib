import QCertBench.QFT.Defs

/-!
# QFTADDER: addition in the Fourier basis (Draper) (statement)

Item `QFTADDER` (`items/QFTADDER/ITEM.md`), library block `qftadder`, a target of the ARITH
family: "apply the QFT to `|b⟩`, then for each bit of `a` a set of mutually commuting conditional
phase rotations `R_k` by `2π/2^k`, then the inverse QFT; the result is `|a⟩|a+b mod 2^n⟩` with no
ancilla qubits." This file defines Draper's circuit on CIRCUIT's registers and states the item's
claims; it proves nothing. `QCertBench.QFTADDER.Main` states `statement : Statement`.

## Source

T. G. Draper, *Addition on a quantum computer*, arXiv:quant-ph/0008033v1 (library source `Dra00`):
§1 (p. 3, "computes `F(a)` … uses `b` to evolve `F(a)` into `F(a + b)`. The inverse quantum Fourier
transform may then be applied and the sum recovered"), §3 (pp. 4–5: `e(t) = e^{2πit}`;
`a = a_n 2^{n-1} + ⋯ + a_1 2^0`, `|a⟩ = |a_n⟩ ⊗ ⋯ ⊗ |a_1⟩`; Eq. (1); Eq. (2)
`|φ_k(a)⟩ = (1/√2)(|0⟩ + e(a/2^k)|1⟩)`; the conditional rotation
`R_k = diag(1, 1, 1, e(1/2^k))`; the QFT wire diagram, whose top wire `|a_n⟩` ends in `|φ_n(a)⟩`),
§4 (p. 6, "`½ n(n + 1)` operations" for the QFT), §5 (p. 6, the Transform Addition diagram and
the trace of `|φ_n(a)⟩`), §6 (p. 7, "all of the operations commute with each other in quantum
addition"). Printed page = PDF page. Formulas and diagrams were checked on rendered pages
(pp. 4–7; the §5 diagram and trace on crops at 250 dpi) on 2026-11-07.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Names.** Draper's names: the register `a` is transformed and receives the sum, the register
  `b` controls the rotations and is unchanged; the block's sentence swaps the two names (R2).
* **Registers.** Draper's `|a⟩ = |a_n⟩ ⊗ ⋯ ⊗ |a_1⟩` with `a = Σ a_i 2^{i-1}` is CIRCUIT's
  convention: the label `a : Qubits n` holds the integer `toNat a`, first wire most significant
  (wire `ℓ` holds Draper's `a_{n-ℓ}`). The adder acts on `Qubits (n + n)`: the register `b` on
  the first `n` wires, the register `a` on the last `n`, as the Transform Addition diagram draws
  them (`|b_n⟩, …, |b_1⟩` above `|φ_n(a)⟩, …, |φ_1(a)⟩`). There are no other wires (R3, R10).
* **The QFT** is §3's circuit, item QFT's `passes n`: on each wire from the top, a Hadamard, then
  `R_2, …, R_{n-t}` controlled by the wires below, with no SWAPs. Its output has `|φ_n(a)⟩` on the
  top wire (R4).
* **The inverse QFT** is CIRCUIT's inverse circuit of §3's circuit: the reversed sequence of the
  adjoint gates (R5).
* **The rotations** are §5's diagram, in its order: for the wire `t` of the register `a`
  (holding `|φ_{n-t}(a)⟩`), the rotations `R_1, …, R_{n-t}`, with `R_{j+1}` controlled by wire
  `t + j` of the register `b` (Draper's `b_{n-t-j}`: "`R_1` rotation from `b_n`, `R_2` rotation
  from `b_{n-1}`, …, `R_n` rotation from `b_1`" for `|φ_n(a)⟩`). Each is CIRCUIT's
  `Gate.ctrl (Gate.R (j + 1))` with its control on the `b` wire; Draper's `R_k` is symmetric in
  its two qubits (R6).
* **Gate counts** are CIRCUIT's `Circuit.size`, one per instruction: Draper's "operations", each
  Hadamard and each conditional rotation counting one (R9).

## Not stated (see `ITEM.md`)

The approximate addition and its `n log₂ n` count (§5, last paragraph; issue ARITH-4), the
parallel time slices (§6), the addition of a classical number (§5, abstract), the qubit counts of
other adders and of Shor's algorithm (§2, §6), and the approximate QFT of §4 (block `aqft`).
-/

namespace QCertBench.QFTADDER

open QCertBench.CIRCUIT QCertBench.QFT

noncomputable section

/-! ## Draper's `φ`-register -/

/-- **Draper (2)**: the register `|φ_n(a)⟩ ⊗ ⋯ ⊗ |φ_1(a)⟩`, top wire first, with
`|φ_k(a)⟩ = (1/√2)(|0⟩ + e(a/2^k)|1⟩)` and `e(t) = e^{2πit}`: wire `t` holds `|φ_{n-t}(a)⟩`. This
is the order in which §3's circuit leaves the factors and §5's diagram takes them. -/
def phiState (n a : ℕ) : State n :=
  prodState (fun t : Fin n => qubitPhase ((a : ℝ) / 2 ^ (n - (t : ℕ))))

/-! ## The circuit -/

/-- The `j`-th rotation on wire `t` of the register `a` (`j = 0, 1, …, n - t - 1`): `R_{j+1}`,
controlled by wire `t + j` of the register `b` (Draper §5: on `|φ_k(a)⟩`, `R_{j+1}` is the
"rotation from `b_{k-j}`"; here `k = n - t`, and `b_{k-j}` is wire `n - (k - j) = t + j`). -/
def addInstr {n : ℕ} (t : Fin n) (j : Fin (n - t)) : Instr Gate (n + n) :=
  ⟨Gate.ctrl (Gate.R ((j : ℕ) + 1)),
    wire2 (Fin.castAdd n ⟨(t : ℕ) + j, by omega⟩) (Fin.natAdd n t) (by
      intro h
      have h' := congrArg Fin.val h
      simp at h'
      omega)⟩

/-- The rotations on wire `t` of the register `a`: `R_1, …, R_{n-t}` in this order. -/
def addPass {n : ℕ} (t : Fin n) : Circuit Gate (n + n) :=
  (List.finRange (n - t)).map (addInstr t)

/-- **Draper §5, Transform Addition**: the rotations on the wires `t = 0, 1, …, n - 1` of the
register `a` in turn (the diagram's order: those on `|φ_n(a)⟩` first). -/
def addStage (n : ℕ) : Circuit Gate (n + n) :=
  (List.finRange n).flatMap addPass

/-- **Draper §3**: the QFT circuit (item QFT's `passes n`, without SWAPs) on the register `a`. -/
def qftStage (n : ℕ) : Circuit Gate (n + n) :=
  Circuit.mapWires (Fin.natAddEmb n) (passes n)

/-- **Draper §1**: the inverse QFT, CIRCUIT's inverse circuit of §3's circuit (the reversed
sequence of the adjoint gates), on the register `a`. -/
def iqftStage (n : ℕ) : Circuit Gate (n + n) :=
  Circuit.mapWires (Fin.natAddEmb n) (Circuit.inverse (fun _ g => g.adjoint) (passes n))

/-- **The QFT adder** (Draper §§1, 3, 5): the QFT on the register `a`, the rotations, the
inverse QFT. -/
def qftAdder (n : ℕ) : Circuit Gate (n + n) :=
  qftStage n ++ addStage n ++ iqftStage n

/-! ## Claims -/

/-- **Draper §3, the QFT circuit.** §3's circuit maps `|a⟩` to `|φ_n(a)⟩ ⊗ ⋯ ⊗ |φ_1(a)⟩`, top
wire first (the diagram's output column and the trace of `|a_n⟩`). This is `F_{2^n}|a⟩`
(Draper (1), item QFT's `qftOp`) with the order of the wires reversed (item QFT's `reversal`). -/
def QFTConvention : Prop :=
  ∀ n : ℕ,
    (∀ a : Qubits n,
      act (Circuit.eval (fun _ g => g.mat) (passes n)) (ket a) = phiState n (toNat a)) ∧
    ∀ a : Qubits n,
      act (Circuit.eval (fun _ g => g.mat) (passes n)) (ket a) =
        act (Circuit.eval (fun _ g => g.mat) (reversal n)) (act (qftOp n) (ket a))

/-- **Draper §5, the trace.** The rotations map `|b⟩ ⊗ |φ_n(a)⟩ ⊗ ⋯ ⊗ |φ_1(a)⟩` to
`|b⟩ ⊗ |φ_n(a + b)⟩ ⊗ ⋯ ⊗ |φ_1(a + b)⟩`, where `a + b` is taken in `ℤ_{2^n}`. -/
def TransformAddition : Prop :=
  ∀ (n : ℕ) (b a : Qubits n),
    act (Circuit.eval (fun _ g => g.mat) (addStage n)) (tensor (ket b) (phiState n (toNat a))) =
      tensor (ket b) (phiState n ((toNat a + toNat b) % 2 ^ n))

/-- **Draper §§1, 5, the adder.** The QFT, the rotations and the inverse QFT map `|b⟩|a⟩` to
`|b⟩|a + b mod 2^n⟩`, on the two `n`-qubit registers and no other qubit. -/
def Adder : Prop :=
  ∀ (n : ℕ) (b a : Qubits n), ∃ s : Qubits n, toNat s = (toNat a + toNat b) % 2 ^ n ∧
    act (Circuit.eval (fun _ g => g.mat) (qftAdder n)) (ket (Fin.append b a)) =
      ket (Fin.append b s)

/-- **Draper §5, §6, commuting rotations** ("a sequence of conditional rotations which are mutually
commutative"; "all of the operations commute with each other in quantum addition"): any two
instructions of the rotation stage have commuting operators, and the rotations in any order have
the operator of the stage. -/
def Commuting : Prop :=
  ∀ n : ℕ,
    (∀ i ∈ addStage n, ∀ i' ∈ addStage n,
      i.eval (fun _ g => g.mat) * i'.eval (fun _ g => g.mat) =
        i'.eval (fun _ g => g.mat) * i.eval (fun _ g => g.mat)) ∧
    ∀ C : Circuit Gate (n + n), List.Perm C (addStage n) →
      Circuit.eval (fun _ g => g.mat) C = Circuit.eval (fun _ g => g.mat) (addStage n)

/-- **The gates** (Draper §§3, 5): every instruction of the rotation stage is a conditional
rotation `R_s`, `1 ≤ s ≤ n`; every instruction of the adder is a Hadamard, a conditional rotation
`R_s` or its adjoint `R_s^†`, `1 ≤ s ≤ n`. -/
def Gates : Prop :=
  ∀ n : ℕ,
    (∀ i ∈ addStage n,
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ n ∧ ctrlPhaseAngle i.gate = some (2 * Real.pi / 2 ^ s)) ∧
    ∀ i ∈ qftAdder n, isH i.gate = true ∨
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ n ∧
        (ctrlPhaseAngle i.gate = some (2 * Real.pi / 2 ^ s) ∨
          ctrlPhaseAngle i.gate = some (-(2 * Real.pi / 2 ^ s)))

/-- **Exact gate counts of the drawn circuits.** The QFT has `n(n + 1)/2` gates (Draper §4,
"`½ n(n + 1)` operations"), the rotation stage `n + (n - 1) + ⋯ + 1 = n(n + 1)/2` (§5's diagram),
the inverse QFT `n(n + 1)/2`; the adder has `2n` Hadamards, `n(n - 1) + n(n + 1)/2` conditional
rotations, and `3 · n(n + 1)/2` gates in all. -/
def Counts : Prop :=
  ∀ n : ℕ,
    Circuit.size (qftStage n) = n * (n + 1) / 2 ∧
    Circuit.size (addStage n) = n * (n + 1) / 2 ∧
    Circuit.size (iqftStage n) = n * (n + 1) / 2 ∧
    Circuit.count (fun _ g => isH g) (qftAdder n) = 2 * n ∧
    Circuit.count (fun _ g => (ctrlPhaseAngle g).isSome) (qftAdder n) =
      n * (n - 1) + n * (n + 1) / 2 ∧
    Circuit.size (qftAdder n) = 3 * (n * (n + 1) / 2)

/-- The statement of item `QFTADDER`. -/
def Statement : Prop :=
  QFTConvention ∧ TransformAddition ∧ Adder ∧ Commuting ∧ Gates ∧ Counts

end

end QCertBench.QFTADDER
