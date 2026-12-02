import QCertBench.CIRCUIT.Model

/-!
# The query (oracle) access model (definitions)

Library input block `query`, introduced by item `AA` (`items/AA/ITEM.md`) on top of the circuit
model of item `CIRCUIT` (`QCertBench.CIRCUIT.Model`). This file only defines; it states and proves
nothing. `QCertBench.AA.Statement` states the block's claim (`PhaseFromBit`). Later items build on
this file, so every definition below is part of the frozen statement of item `AA`.

## Sources

* R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (library source `dW`), §2.4:
  the input is a "black-box" (an "oracle"); the bit oracle `O_x : |i, b⟩ ↦ |i, b ⊕ x_i⟩` is a
  permutation matrix and hence unitary; "one application of this black-box is called a query";
  setting the target bit to `|−⟩ = H|1⟩` gives the phase oracle `O_{x,±} : |i⟩ ↦ (-1)^{x_i}|i⟩`.
* L. Lin, *Lecture Notes on Quantum Algorithms for Scientific Computation*, arXiv:2201.08309v1
  (library source `LL`), §1.10: the cost is "the query complexity", the number of queries to a
  "black-box unitary operator `U_f`"; Example 1.16, the phase oracle `U_f|x⟩ = (-1)^{f(x)}|x⟩`;
  Example 1.17, an oracle specified only on some vectors (any unitary with that action).
* Nielsen–Chuang §6.1.1 is in the block's `found` list; no copy was available, so nothing here
  was checked against it.

## Model (each point is a reading choice listed in `items/AA/ITEM.md`, part Q)

* **Black boxes.** A program may call the black boxes `i : ι`. Box `i` is a unitary `U i` on
  `size i` qubits. A program is chosen before the boxes, and a theorem about it holds for every
  value of the boxes (every unitary, or every unitary with a stated action, as in Lin Lin
  Example 1.17). So a box is a universally quantified hypothesis and is never implemented
  (AGENTS.md rule 3).
* **Access is granted explicitly.** `Access` records whether the inverse and the controlled
  version of a box may be called. The symbols of box `i` are those of `BoxSym (size i) (acc i)`:
  the box itself always; `inv` (`U†`) only with inverse access; `ctrl` (controlled `U`) only with
  controlled access; and `ctrlInv` (controlled `U†`) only with both. An elementary gate cannot
  control a box symbol: `Gate.ctrl` applies to elementary gates only.
* **Programs** are circuits of item `CIRCUIT` over the alphabet `QSym`: each instruction is an
  elementary gate or a box symbol, placed on distinct wires. A box symbol is interpreted by its
  box's unitary `U` as `U`, `U†`, `controlled U` or `controlled U†`. Elementary gates keep
  `Gate.mat`.
* **Query complexity counts oracle calls** (de Wolf §2.4; Lin Lin §1.10). `Program.queries`
  counts the instructions that call a box, and `Program.calls i c` those that call box `i` in the
  way `c`. Both are computed from the same instruction list as the operator `Program.eval`. Gate
  counts are `Circuit.size` and `Circuit.count` of item `CIRCUIT` and are kept apart.
* **Bit and phase oracles** of a Boolean function `f` on the basis labels of `n` qubits:
  `bitOracle f` on `n + 1` qubits, address on the first `n` wires and target on the last, and
  `phaseOracle f` on `n` qubits. Either can be the unitary of a box.
-/

namespace QCertBench.Query

open QCertBench.CIRCUIT Matrix

noncomputable section

/-! ## Black boxes and their access -/

/-- The access a program has to a black box `U`, besides calling `U` itself (block `query`:
"inverse and controlled access are separate permissions that must be granted explicitly"). -/
structure Access where
  /-- Whether the inverse `U†` may be called. -/
  inverse : Bool
  /-- Whether the controlled version of `U` may be called. -/
  controlled : Bool

/-- The ways a program can call a black box. -/
inductive Call
  /-- `U` itself. -/
  | fwd
  /-- `U†`. -/
  | inv
  /-- Controlled `U`. -/
  | ctrl
  /-- Controlled `U†`. -/
  | ctrlInv
  deriving DecidableEq

/-- The symbols for calling a black box on `k` qubits with access `acc`, indexed by the number of
qubits each symbol acts on. -/
inductive BoxSym (k : ℕ) (acc : Access) : ℕ → Type
  /-- The box `U` itself. -/
  | fwd : BoxSym k acc k
  /-- `U†`, only with inverse access. -/
  | inv : acc.inverse = true → BoxSym k acc k
  /-- `controlled U` (control on the first wire), only with controlled access. -/
  | ctrl : acc.controlled = true → BoxSym k acc (1 + k)
  /-- `controlled U†`, only with both inverse and controlled access. -/
  | ctrlInv : acc.inverse = true → acc.controlled = true → BoxSym k acc (1 + k)

namespace BoxSym

variable {k : ℕ} {acc : Access}

/-- The way a symbol calls its box. -/
def call : {j : ℕ} → BoxSym k acc j → Call
  | _, fwd => .fwd
  | _, inv _ => .inv
  | _, ctrl _ => .ctrl
  | _, ctrlInv _ _ => .ctrlInv

/-- The operator of a symbol when the box is `U`: `U`, `U†`, `controlled U` or `controlled U†`
(`controlled` is item `CIRCUIT`'s `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U`). -/
def mat (U : Op k) : {j : ℕ} → BoxSym k acc j → Op j
  | _, fwd => U
  | _, inv _ => Uᴴ
  | _, ctrl _ => controlled U
  | _, ctrlInv _ _ => controlled Uᴴ

end BoxSym

/-! ## Programs that call black boxes -/

/-- The alphabet of programs that may call the black boxes `i : ι` (box `i` on `size i` qubits,
with access `acc i`): an elementary gate (`Sum.inl`) or a symbol of one box (`Sum.inr ⟨i, s⟩`). -/
abbrev QSym (ι : Type) (size : ι → ℕ) (acc : ι → Access) (j : ℕ) : Type :=
  Gate j ⊕ Σ i : ι, BoxSym (size i) (acc i) j

/-- A program on `n` qubits that may call the black boxes `i : ι`: a circuit of item `CIRCUIT` over
the alphabet `QSym ι size acc`, its instructions in time order. -/
abbrev Program (ι : Type) (size : ι → ℕ) (acc : ι → Access) (n : ℕ) : Type :=
  Circuit (QSym ι size acc) n

variable {ι : Type} {size : ι → ℕ} {acc : ι → Access}

/-- The operators of the symbols when box `i` is the unitary `U i`: elementary gates by
`Gate.mat`, box symbols by `BoxSym.mat`. -/
def interp (U : ∀ i, Op (size i)) : ∀ j, QSym ι size acc j → Op j
  | _, .inl g => g.mat
  | _, .inr s => s.2.mat (U s.1)

namespace Program

variable {n : ℕ}

/-- The operator of a program when box `i` is the unitary `U i`. -/
def eval (U : ∀ i, Op (size i)) (P : Program ι size acc n) : Op n :=
  Circuit.eval (interp U) P

/-- The state a program leaves when it starts in `φ` and box `i` is `U i`. -/
def run (U : ∀ i, Op (size i)) (P : Program ι size acc n) (φ : State n) : State n :=
  act (P.eval U) φ

/-- The query count: the number of instructions that call a black box (any box, any way). -/
def queries (P : Program ι size acc n) : ℕ :=
  Circuit.count (fun _ s => s.isRight) P

/-- The number of instructions that call box `i` in the way `c`. -/
def calls [DecidableEq ι] (i : ι) (c : Call) (P : Program ι size acc n) : ℕ :=
  Circuit.count
    (fun _ s => Sum.elim (fun _ => false) (fun b => decide (b.1 = i ∧ b.2.call = c)) s) P

/-- A circuit of elementary gates as a program that calls no box. -/
def ofCircuit (C : Circuit Gate n) : Program ι size acc n :=
  List.map (fun i => ⟨Sum.inl i.gate, i.wires⟩) C

end Program

/-! ## Bit and phase oracles (de Wolf §2.4; Lin Lin Example 1.16) -/

section Oracles

variable {n : ℕ}

/-- The address of a label of `n + 1` qubits: its first `n` bits. -/
def addr (y : Qubits (n + 1)) : Qubits n :=
  fun i => y (Fin.castAdd 1 i)

/-- The target bit of a label of `n + 1` qubits: its last bit. -/
def target (y : Qubits (n + 1)) : Fin 2 :=
  y (Fin.last n)

/-- `|i, b⟩ ↦ |i, b ⊕ f(i)⟩` on basis labels (in `Fin 2`, `b + c` is `b ⊕ c`). -/
def bitFlip (f : Qubits n → Fin 2) (y : Qubits (n + 1)) : Qubits (n + 1) :=
  Fin.append (addr y) ![target y + f (addr y)]

/-- The bit oracle `O_f : |i, b⟩ ↦ |i, b ⊕ f(i)⟩` (de Wolf §2.4), the permutation matrix of
`bitFlip f`: address on the first `n` wires, target on the last. -/
def bitOracle (f : Qubits n → Fin 2) : Op (n + 1) :=
  Matrix.of fun x y => if x = bitFlip f y then 1 else 0

/-- The phase oracle `O_{f,±} : |i⟩ ↦ (-1)^{f(i)}|i⟩` (de Wolf §2.4; Lin Lin (1.89)). -/
def phaseOracle (f : Qubits n → Fin 2) : Op n :=
  Matrix.diagonal fun x => (-1 : ℂ) ^ (f x : ℕ)

end Oracles

/-- `|−⟩ = H|1⟩ = (|0⟩ − |1⟩)/√2` (de Wolf §2.4). -/
def ketMinus : State 1 :=
  act Gate.H.mat (ket ![1])

end

end QCertBench.Query
