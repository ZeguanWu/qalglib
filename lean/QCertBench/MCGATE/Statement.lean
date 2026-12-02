import QCertBench.MBU.Statement

/-!
# MCGATE: multi-controlled gates, reflections and controlled circuits from gates of arity at most
two, with gate counts (statement)

Item `MCGATE` (`items/MCGATE/ITEM.md`), item 246 of the SSO job, library block `mcgate` (library
version 2026-11-23, wave 11), family `SSOQLSP`. A general block shared by the later SSO items
(`taylorgates`, `ssooracle`, `ssogates`). This file defines the constructions and states the
claims; it proves nothing. Every definition below is part of the frozen statement.

## Source

M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniversary
edition (library source `NC`), §4.3 "Controlled operations": Fig. 4.7 (`C^n(U)`, book p. 181),
Fig. 4.8 and Exercise 4.21 (`C²(U)`, pp. 181–182), Fig. 4.9 and Exercise 4.24 (the Toffoli gate
from Hadamard, phase, controlled-NOT and `π/8` gates, p. 182), the text on `C^n(U)` (pp. 183–184:
"makes use of a small number (`n − 1`) of working qubits, which all start and end in the state
`|0⟩`") with Fig. 4.10 (p. 184), and the text on conditioning on `0` before Figs. 4.11–4.12
(p. 184). Book page + 28 = PDF page. Checked on rendered pages (PDF pp. 209–212) on 2026-11-23,
Fig. 4.9 on a 300-dpi crop.

Y. Subaşı, R. D. Somma, D. Orsucci, arXiv:1805.10549v2 (library source `SSO19`): main text p. 4
("it may require `O(n)` two-qubit gates"), Supp. p. 9 ("the unitaries `e^{iP}`, which is
`O(log N) = O(n)`"). SSO19 is the reason for the block, not a source of its claims.

NC gives the circuits of Figs. 4.8–4.9 with exercises to verify them and describes Fig. 4.10 in
its text without a proof; it states no gate counts. The proofs and the counts are local
derivations (issue SSO-24), required by the owner's rules for the SSO job.

## Model (each point is a reading choice listed in `items/MCGATE/ITEM.md`)

* **Gates and circuits** are item `CIRCUIT`'s: the symbols `H`, `X`, `R_φ`, `R_y(θ)`, `SWAP` and
  `ctrl g` (control on the first wire; `ctrl` nests), circuits as instruction lists, the operator
  `Circuit.eval` (first instruction acts first), the gate count `Circuit.size`. `T = R_{π/4}`,
  `T† = R_{-π/4}`, `S = R_{π/2}`, `oneC` and `tCount` are item `MBU`'s, `cnotC` item `ARITH`'s,
  `AA.refl0 m = 1 − 2|0^m⟩⟨0^m|` item `AA`'s.
* **Two-qubit gate** (issue SSO-24): a gate of arity at most 2 (`TwoQubit`), one-qubit gates
  included. Every count below counts every gate, one-qubit gates too.
* **Clean implementation** (block `mcgate` (D)): a circuit `C` on `m + w` wires implements `U` on
  its first `m` wires with `w` clean work qubits when `C(ψ ⊗ |0^w⟩) = (Uψ) ⊗ |0^w⟩` for every
  state `ψ` (`CleanImpl`), so the work qubits come back in `|0^w⟩` jointly with every data state,
  entangled or not.
* **Controls.** `mctrlOn b U` on `k + m` wires applies `U` to the last `m` wires when the first `k`
  wires are in the basis state `|b⟩` and the identity otherwise; `mctrl k U` takes `b = 1^k`
  (NC Fig. 4.7's `C^k(U)`); the open-circle controls of NC p. 184 are the zeros of `b`.
* **Layout of `C^k(g)`** (`mcCirc`): on `(k + 1) + (k − 1)` wires, control `i` is wire `i`, the
  target is wire `k`, work qubit `j` is wire `k + 1 + j`. For `k ≥ 2` the network is NC Fig. 4.10:
  Toffoli gates `(c₀, c₁ → w₀)`, `(w₀, c₂ → w₁)`, …, `ctrl g` from the last work qubit, and the same
  Toffoli gates in reverse order; each Toffoli gate is the 16-gate circuit of NC Fig. 4.9. For
  `k = 1` it is `ctrl g`, for `k = 0` the gate `g` (the count formula `32(k − 1) + 1` with natural
  subtraction covers both).
* **Reflections** (`reflCirc k m`): on `(k + m) + (k + m − 2)` wires, `k` controls first, then the
  `m` reflected wires: `X^{⊗m}`, `C^{k+m−1}(Z)` with `Z = R_π`, target the last reflected wire, and
  `X^{⊗m}` (block `mcgate` (3)). `reflZeroCirc m` is the same with no control, on `m + (m − 2)`.
* **Controlled circuits** (`ctrlCirc`): on `(1 + m) + 1` wires (control, data, one work qubit),
  each gate is replaced by its controlled version: `ctrl g` for a one-qubit `g`; `C²(g)` by
  `mcCirc`'s network with one work qubit for `ctrl g`; `CNOT`, Toffoli, `CNOT` for `SWAP` (block
  `mcgate` (4)). A gate of arity above 2 (outside the claim) gets a single `ctrl` instruction.
* **Clean composition** (block `mcgate` (5)): products, placement on other wires (`sumEmb`), and
  substitution of clean circuits for the symbols of a circuit or program (`substW`, item
  `EIGFILTER`'s `subst` with a shared work register), over any alphabet, so over item `AA`'s
  programs with black boxes too.
-/

namespace QCertBench.MCGATE

open Matrix QCertBench.CIRCUIT
open scoped Kronecker

noncomputable section

variable {N : ℕ}

/-! ## Two-qubit gates and clean implementations (block `mcgate` (D)) -/

/-- The meaning of `CIRCUIT`'s gate symbols: `Gate.mat`. -/
abbrev gateI : ∀ k, Gate k → Op k := fun _ g => g.mat

/-- **Two-qubit gates** (issue SSO-24): every instruction of `C` acts on at most two qubits. For
`CIRCUIT`'s gates these are `H`, `X`, `R_φ`, `R_y(θ)` (one qubit), `SWAP` and `ctrl g` for a
one-qubit `g` (two qubits). -/
def TwoQubit {G : ℕ → Type} {n : ℕ} (C : Circuit G n) : Prop :=
  ∀ i ∈ C, i.arity ≤ 2

/-- **Clean implementation**: the circuit `C` on `m + w` wires implements `U` on its first `m`
wires with `w` clean work qubits, `C(ψ ⊗ |0^w⟩) = (Uψ) ⊗ |0^w⟩` for every `ψ`, when each symbol `g`
means `I k g`. -/
def CleanImpl {G : ℕ → Type} (I : ∀ k, G k → Op k) {m w : ℕ} (C : Circuit G (m + w))
    (U : Op m) : Prop :=
  ∀ ψ : State m, act (Circuit.eval I C) (tensor ψ (ket (0 : Qubits w))) = tensor (act U ψ) (ket 0)

/-- **`U` controlled on the basis state `|b⟩` of `k` qubits**: `(1 − |b⟩⟨b|) ⊗ I + |b⟩⟨b| ⊗ U`, the
controls on the first `k` wires (NC Fig. 4.7; zeros of `b` are NC p. 184's open circles). -/
def mctrlOn {k m : ℕ} (b : Qubits k) (U : Op m) : Op (k + m) :=
  reindex (Fin.appendEquiv k m) (Fin.appendEquiv k m)
    ((1 - proj b) ⊗ₖ (1 : Op m) + proj b ⊗ₖ U)

/-- **`C^k(U)`** (NC Fig. 4.7): `U` on the last `m` wires when the first `k` wires are all `1`. -/
def mctrl (k : ℕ) {m : ℕ} (U : Op m) : Op (k + m) :=
  mctrlOn (fun _ => 1) U

/-! ## Gate kinds (for the counts of NC Fig. 4.9) -/

/-- The symbol is `H`. -/
def isH : {k : ℕ} → Gate k → Bool
  | _, .H => true
  | _, _ => false

/-- The symbol is `CNOT = ctrl X`. -/
def isCNOT : {k : ℕ} → Gate k → Bool
  | _, .ctrl .X => true
  | _, _ => false

open Classical in
/-- The symbol is `S = R_{π/2}`. -/
def isS : {k : ℕ} → Gate k → Bool
  | _, .phase φ => decide (φ = Real.pi / 2)
  | _, _ => false

/-! ## (1) The Toffoli gate (NC Fig. 4.9) -/

/-- `ctrl g` with control `c` and target `t` (`g` a one-qubit gate); no instruction if `c = t`,
as `ARITH`'s `cnotC`. -/
def ctrlC (g : Gate 1) (c t : Fin N) : Circuit Gate N :=
  if h : c = t then [] else [⟨Gate.ctrl g, ⟨![c, t], ARITH.injective_vec2 h⟩⟩]

/-- **NC Fig. 4.9**: the Toffoli gate with controls `a`, `b` and target `t`, in time order (gates
drawn in one column act on different wires and commute; they are listed top wire first). -/
def ncToffoli (a b t : Fin N) : Circuit Gate N :=
  MBU.oneC Gate.H t ++ ARITH.cnotC b t ++ MBU.oneC MBU.Tdg t ++ ARITH.cnotC a t ++
    MBU.oneC MBU.T t ++ ARITH.cnotC b t ++ MBU.oneC MBU.Tdg t ++ ARITH.cnotC a t ++
    MBU.oneC MBU.Tdg b ++ MBU.oneC MBU.T t ++ ARITH.cnotC a b ++ MBU.oneC Gate.H t ++
    MBU.oneC MBU.Tdg b ++ ARITH.cnotC a b ++ MBU.oneC MBU.T a ++ MBU.oneC MBU.S b

/-! ## (2) `C^k(g)` (NC Fig. 4.10) -/

/-- An `X` on each wire of `zs`, in order. -/
def xOn (zs : List (Fin N)) : Circuit Gate N :=
  zs.flatMap fun j => MBU.oneC Gate.X j

/-- **NC Fig. 4.10** on given wires, with target `t` and the one-qubit gate `g`: while controls
`c :: cs` and work wires `w :: ws` remain, the Toffoli gate `(acc, c → w)`, the network for
`(w, cs, ws)`, and the same Toffoli gate again; at the end `ctrl g` from `acc` to `t`. -/
def mcNet (t : Fin N) (g : Gate 1) : Fin N → List (Fin N) → List (Fin N) → Circuit Gate N
  | acc, c :: cs, w :: ws => ncToffoli acc c w ++ mcNet t g w cs ws ++ ncToffoli acc c w
  | acc, _, _ => ctrlC g acc t

/-- `g` on `t` controlled by the wires `cs` (work wires `ws`): `g` itself with no control,
otherwise `mcNet` with the first control as the accumulator. -/
def mcGate (t : Fin N) (g : Gate 1) : List (Fin N) → List (Fin N) → Circuit Gate N
  | [], _ => MBU.oneC g t
  | c :: cs, ws => mcNet t g c cs ws

/-- Control `i` of `C^k(g)`: wire `i`. -/
def mcCtrlW (k : ℕ) (i : Fin k) : Fin ((k + 1) + (k - 1)) :=
  ⟨i, by have := i.isLt; omega⟩

/-- The target of `C^k(g)`: wire `k`. -/
def mcTgtW (k : ℕ) : Fin ((k + 1) + (k - 1)) :=
  ⟨k, by omega⟩

/-- Work qubit `j` of `C^k(g)`: wire `k + 1 + j`. -/
def mcWorkW (k : ℕ) (j : Fin (k - 1)) : Fin ((k + 1) + (k - 1)) :=
  ⟨k + 1 + j, by have := j.isLt; omega⟩

/-- **`C^k(g)`** on `(k + 1) + (k − 1)` wires: NC Fig. 4.10 with controls `0, …, k − 1`, target
`k` and work qubits `k + 1, …, 2k − 1`. -/
def mcCirc (k : ℕ) (g : Gate 1) : Circuit Gate ((k + 1) + (k - 1)) :=
  mcGate (mcTgtW k) g ((List.finRange k).map (mcCtrlW k)) ((List.finRange (k - 1)).map (mcWorkW k))

/-- **`g` controlled on `|b⟩`**: an `X` on each control `i` with `b i = 0`, `mcCirc k g`, and the
same `X` gates again (NC p. 184, Figs. 4.11–4.12). -/
def mcCircOn (k : ℕ) (b : Qubits k) (g : Gate 1) : Circuit Gate ((k + 1) + (k - 1)) :=
  xOn (((List.finRange k).filter fun i => b i = 0).map (mcCtrlW k)) ++ mcCirc k g ++
    xOn (((List.finRange k).filter fun i => b i = 0).map (mcCtrlW k))

/-! ## (3) Reflections -/

/-- `X` on the wires `rs` and `t`, then `C^{|cs|+|rs|}(Z)` (`Z = R_π`) with controls `cs ++ rs`,
target `t` and work wires `ws`, then the same `X` gates (block `mcgate` (3)). -/
def reflNet (cs rs : List (Fin N)) (t : Fin N) (ws : List (Fin N)) : Circuit Gate N :=
  xOn (rs ++ [t]) ++ mcGate t (Gate.phase Real.pi) (cs ++ rs) ws ++ xOn (rs ++ [t])

/-- **The reflection `1 − 2|0^m⟩⟨0^m|` controlled by `k` qubits** on `(k + m) + (k + m − 2)` wires:
controls `0, …, k − 1`, reflected wires `k, …, k + m − 1` (the last one the target of `Z`), work
wires after them. Nothing for `m = 0` (outside the claim). -/
def reflCirc (k : ℕ) : (m : ℕ) → Circuit Gate ((k + m) + (k + m - 2))
  | 0 => []
  | m + 1 =>
    reflNet ((List.finRange k).map fun i : Fin k => ⟨i, by have := i.isLt; omega⟩)
      ((List.finRange m).map fun j : Fin m => ⟨k + j, by have := j.isLt; omega⟩) ⟨k + m, by omega⟩
      ((List.finRange (k + (m + 1) - 2)).map fun j : Fin (k + (m + 1) - 2) =>
        ⟨k + (m + 1) + j, by have := j.isLt; omega⟩)

/-- **The reflection `1 − 2|0^m⟩⟨0^m|`** with no control, on `m + (m − 2)` wires: reflected wires
`0, …, m − 1`, work wires after them. Nothing for `m = 0` (outside the claim). -/
def reflZeroCirc : (m : ℕ) → Circuit Gate (m + (m - 2))
  | 0 => []
  | m + 1 =>
    reflNet [] ((List.finRange m).map fun j : Fin m => ⟨j, by have := j.isLt; omega⟩) ⟨m, by omega⟩
      ((List.finRange (m + 1 - 2)).map fun j : Fin (m + 1 - 2) =>
        ⟨m + 1 + j, by have := j.isLt; omega⟩)

/-! ## (4) Controlled circuits -/

/-- The wires of `a + b` qubits placed into `c + d` qubits: the first `a` by `e`, the last `b` by
`f` (`Fin.castAdd d ∘ e` and `Fin.natAdd c ∘ f`). -/
def sumEmb {a b c d : ℕ} (e : Fin a ↪ Fin c) (f : Fin b ↪ Fin d) : Fin (a + b) ↪ Fin (c + d) :=
  (finSumFinEquiv.symm.toEmbedding.trans (Function.Embedding.sumMap e f)).trans
    finSumFinEquiv.toEmbedding

/-- The controlled version of `ctrl u` on `(1 + (1 + k)) + 1` wires (new control, `u`'s control,
`u`'s wires, work qubit): for a one-qubit `u`, `C²(u)` by `mcNet` (Toffoli into the work qubit,
`ctrl u` from it, Toffoli); a single `ctrl` instruction otherwise (arity above 2). -/
def ctrlCtrlGate : {k : ℕ} → Gate k → Circuit Gate ((1 + (1 + k)) + 1)
  | _, .H => mcNet 2 .H 0 [1] [3]
  | _, .X => mcNet 2 .X 0 [1] [3]
  | _, .phase φ => mcNet 2 (.phase φ) 0 [1] [3]
  | _, .Ry θ => mcNet 2 (.Ry θ) 0 [1] [3]
  | _, .SWAP => [⟨Gate.ctrl (Gate.ctrl Gate.SWAP), Fin.castAddEmb 1⟩]
  | _, .ctrl g => [⟨Gate.ctrl (Gate.ctrl (Gate.ctrl g)), Fin.castAddEmb 1⟩]

/-- **The controlled version of one gate** on `(1 + k) + 1` wires: wire `0` the new control, wires
`1, …, k` the gate's wires, the last wire a work qubit. `ctrl g` for a one-qubit `g`; for
`ctrl u`, `ctrlCtrlGate u`; for `SWAP`, `CNOT`, Toffoli, `CNOT`. -/
def ctrlGate : {k : ℕ} → Gate k → Circuit Gate ((1 + k) + 1)
  | _, .H => ctrlC .H 0 1
  | _, .X => ctrlC .X 0 1
  | _, .phase φ => ctrlC (.phase φ) 0 1
  | _, .Ry θ => ctrlC (.Ry θ) 0 1
  | _, .SWAP => ARITH.cnotC 2 1 ++ ncToffoli 0 1 2 ++ ARITH.cnotC 2 1
  | _, .ctrl g => ctrlCtrlGate g

/-- The controlled version of one instruction of a circuit on `m` wires, on `(1 + m) + 1` wires
(control, the circuit's wires, one work qubit). -/
def ctrlInstr {m : ℕ} (i : Instr Gate m) : Circuit Gate ((1 + m) + 1) :=
  Circuit.mapWires (sumEmb (sumEmb (Function.Embedding.refl (Fin 1)) i.wires)
    (Function.Embedding.refl (Fin 1))) (ctrlGate i.gate)

/-- **The controlled circuit** (block `mcgate` (4)): each instruction replaced by its controlled
version, on `(1 + m) + 1` wires. -/
def ctrlCirc {m : ℕ} (C : Circuit Gate m) : Circuit Gate ((1 + m) + 1) :=
  C.flatMap ctrlInstr

/-- The controlled circuit of a circuit on `d + w` wires (data, then `w` work qubits), regrouped as
`(1 + d) + (w + 1)`: control and data first, then the `w` work qubits and the new one. -/
def ctrlCircW {d w : ℕ} (C : Circuit Gate (d + w)) : Circuit Gate ((1 + d) + (w + 1)) :=
  Circuit.mapWires (finCongr (by omega)).toEmbedding (ctrlCirc C)

/-! ## (5) Substitution with a shared work register -/

/-- **Substitution with work qubits**: each instruction of `C` (alphabet `G`, `n` wires) replaced by
the circuit `f` gives for its symbol, on the instruction's wires and the `w` work wires shared by
all of them (item `EIGFILTER`'s `subst` with a work register). -/
def substW {G G' : ℕ → Type} {w : ℕ} (f : ∀ k, G k → Circuit G' (k + w)) {n : ℕ}
    (C : Circuit G n) : Circuit G' (n + w) :=
  C.flatMap fun i =>
    Circuit.mapWires (sumEmb i.wires (Function.Embedding.refl (Fin w))) (f i.arity i.gate)

/-! ## The claims -/

/-- **(1) Toffoli** (NC Fig. 4.9, Exercise 4.24, book p. 182): on three distinct wires the 16-gate
circuit (6 `CNOT`, 2 `H`, 7 `T` or `T†`, one `S`) equals `ctrl (ctrl X)` exactly, and all its
gates are two-qubit gates. -/
def Toffoli : Prop :=
  ∀ (N : ℕ) (a b t : Fin N) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t),
    MBU.gateOp (ncToffoli a b t) =
        embed ⟨![a, b, t], ARITH.injective_vec3 hab hat hbt⟩ (Gate.ctrl (Gate.ctrl Gate.X)).mat ∧
      Circuit.size (ncToffoli a b t) = 16 ∧ TwoQubit (ncToffoli a b t) ∧
      Circuit.count (fun _ g => isCNOT g) (ncToffoli a b t) = 6 ∧
      Circuit.count (fun _ g => isH g) (ncToffoli a b t) = 2 ∧
      MBU.tCount (ncToffoli a b t) = 7 ∧
      Circuit.count (fun _ g => isS g) (ncToffoli a b t) = 1

/-- **(2) `C^k(g)`** (NC Fig. 4.10, text pp. 183–184; p. 184 for controls on `0`): for every
one-qubit gate `g` and every `k`, `mcCirc k g` implements `C^k(g)` with `k − 1` clean work qubits in
`32(k − 1) + 1` two-qubit gates; with controls on the basis state `|b⟩` it takes at most `2k` more
gates (`X` before and after each control on `0`). -/
def MultiControlled : Prop :=
  ∀ (k : ℕ) (g : Gate 1),
    CleanImpl gateI (mcCirc k g) (mctrl k g.mat) ∧
      Circuit.size (mcCirc k g) = 32 * (k - 1) + 1 ∧ TwoQubit (mcCirc k g) ∧
      ∀ b : Qubits k,
        CleanImpl gateI (mcCircOn k b g) (mctrlOn b g.mat) ∧
          Circuit.size (mcCircOn k b g) ≤ 32 * (k - 1) + 1 + 2 * k ∧ TwoQubit (mcCircOn k b g)

/-- **(3) Reflections** (block `mcgate` (3); SSO19 Supp. p. 9's `e^{iπP}`):
`e^{iπ|0^m⟩⟨0^m|} = 1 − 2|0^m⟩⟨0^m|`; for `m ≥ 1` and `k ≥ 0` this reflection controlled by `k`
qubits is `X^{⊗m} C^{k+m−1}(Z) X^{⊗m}`, in at most `32(k + m) + 2m` two-qubit gates with
`k + m − 2 ≤ k + m` clean work qubits; and with no control on `m + (m − 2)` wires. -/
def Reflection : Prop :=
  (∀ m : ℕ, NormedSpace.exp (((Real.pi : ℂ) * Complex.I) • proj (0 : Qubits m)) = AA.refl0 m) ∧
  (∀ k m : ℕ, 1 ≤ m →
    CleanImpl gateI (reflCirc k m) (mctrl k (AA.refl0 m)) ∧
      Circuit.size (reflCirc k m) ≤ 32 * (k + m) + 2 * m ∧ TwoQubit (reflCirc k m)) ∧
  (∀ m : ℕ, 1 ≤ m →
    CleanImpl gateI (reflZeroCirc m) (AA.refl0 m) ∧
      Circuit.size (reflZeroCirc m) ≤ 32 * m + 2 * m ∧ TwoQubit (reflZeroCirc m))

/-- **(4) Controlled circuits** (block `mcgate` (4)): for every circuit `C` of two-qubit gates on
`m` wires, `ctrlCirc C` implements `controlled (C)` on `1 + m` wires with one clean work qubit in at
most `33 |C|` two-qubit gates, and the inverse circuit implements `C†` with `|C|` two-qubit gates.
If `C` on `d + w` wires implements `U` with `w` clean work qubits, the regrouped `ctrlCircW C`
implements `controlled U` with `w + 1` clean work qubits, in at most `33 |C|` two-qubit gates. -/
def ControlledCircuit : Prop :=
  (∀ (m : ℕ) (C : Circuit Gate m), TwoQubit C →
    CleanImpl gateI (ctrlCirc C) (controlled (MBU.gateOp C)) ∧
      Circuit.size (ctrlCirc C) ≤ 33 * Circuit.size C ∧ TwoQubit (ctrlCirc C) ∧
      MBU.gateOp (Circuit.inverse (fun _ g => g.adjoint) C) = (MBU.gateOp C)ᴴ ∧
      Circuit.size (Circuit.inverse (fun _ g => g.adjoint) C) = Circuit.size C ∧
      TwoQubit (Circuit.inverse (fun _ g => g.adjoint) C)) ∧
  (∀ (d w : ℕ) (C : Circuit Gate (d + w)) (U : Op d), TwoQubit C → CleanImpl gateI C U →
    CleanImpl gateI (ctrlCircW C) (controlled U) ∧
      Circuit.size (ctrlCircW C) ≤ 33 * Circuit.size C ∧ TwoQubit (ctrlCircW C))

/-- **(5) Clean work composes** (block `mcgate` (5)), over any alphabet `G` with meaning `I` (so
over programs with black boxes too): the product of clean implementations is a clean
implementation of the product; a clean implementation placed on other wires (work wires into work
wires) implements the placed operator; substituting clean circuits for the symbols of a circuit
implements the circuit's operator, and the gate counts add; the inverse of a clean implementation
of a unitary `U` implements `U†`. Two-qubit gates stay two-qubit gates throughout. -/
def CleanCompose : Prop :=
  (∀ (G : ℕ → Type) (I : ∀ k, G k → Op k) (m w : ℕ) (C₁ C₂ : Circuit G (m + w)) (U₁ U₂ : Op m),
    CleanImpl I C₁ U₁ → CleanImpl I C₂ U₂ →
      CleanImpl I (C₁ ++ C₂) (U₂ * U₁) ∧
        Circuit.size (C₁ ++ C₂) = Circuit.size C₁ + Circuit.size C₂ ∧
        (TwoQubit C₁ → TwoQubit C₂ → TwoQubit (C₁ ++ C₂))) ∧
  (∀ (G : ℕ → Type) (I : ∀ k, G k → Op k) (k n w w' : ℕ) (e : Fin k ↪ Fin n) (f : Fin w ↪ Fin w')
      (D : Circuit G (k + w)) (V : Op k),
    CleanImpl I D V →
      CleanImpl I (Circuit.mapWires (sumEmb e f) D) (embed e V) ∧
        Circuit.size (Circuit.mapWires (sumEmb e f) D) = Circuit.size D ∧
        (TwoQubit D → TwoQubit (Circuit.mapWires (sumEmb e f) D))) ∧
  (∀ (G G' : ℕ → Type) (I : ∀ k, G k → Op k) (I' : ∀ k, G' k → Op k) (w : ℕ)
      (f : ∀ k, G k → Circuit G' (k + w)), (∀ (k : ℕ) (g : G k), CleanImpl I' (f k g) (I k g)) →
    ∀ (n : ℕ) (C : Circuit G n),
      CleanImpl I' (substW f C) (Circuit.eval I C) ∧
        Circuit.size (substW f C) = (C.map fun i => Circuit.size (f i.arity i.gate)).sum ∧
        (∀ p : ∀ k, G' k → Bool,
          Circuit.count p (substW f C) = (C.map fun i => Circuit.count p (f i.arity i.gate)).sum) ∧
        ((∀ (k : ℕ) (g : G k), TwoQubit (f k g)) → TwoQubit (substW f C))) ∧
  (∀ (G : ℕ → Type) (I : ∀ k, G k → Op k) (adj : ∀ k, G k → G k),
    (∀ (k : ℕ) (g : G k), I k g ∈ unitaryGroup (Qubits k) ℂ) →
    (∀ (k : ℕ) (g : G k), I k (adj k g) = (I k g)ᴴ) →
    ∀ (m w : ℕ) (C : Circuit G (m + w)) (U : Op m), U ∈ unitaryGroup (Qubits m) ℂ →
      CleanImpl I C U →
        CleanImpl I (Circuit.inverse adj C) Uᴴ ∧
          Circuit.size (Circuit.inverse adj C) = Circuit.size C ∧
          (TwoQubit C → TwoQubit (Circuit.inverse adj C)))

/-- **Block `mcgate`**: claims (1)–(5). -/
def Statement : Prop :=
  Toffoli ∧ MultiControlled ∧ Reflection ∧ ControlledCircuit ∧ CleanCompose

end

end QCertBench.MCGATE
