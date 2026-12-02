import Mathlib

/-!
# CIRCUIT: the shared circuit and measurement model (definitions)

Item `CIRCUIT` (`items/CIRCUIT/ITEM.md`), library blocks `circuit` and `measure`, with block
`tensor` (Mathlib's `Matrix.kronecker`) for registers. This file only defines; it states and
proves nothing. `QCertBench.CIRCUIT.Statement` states the item's claims about these definitions.
Later items build on this file, so every definition below is part of the frozen statement.

## Sources

* R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (library source `dW`):
  §1.2.2 (measurement), §1.3 (qubits, registers, measuring part of a register), §1.4
  (elementary gates, controlled-`U`), §2.1.2 (quantum circuits, the inverse circuit), §4.5
  (`R_s`, the inverse QFT circuit).
* L. Lin, *Lecture Notes on Quantum Algorithms for Scientific Computation*, arXiv:2201.08309v1
  (library source `LL`): §1.1 (postulates, Eqs. (1.10), (1.19)–(1.23), (1.31)), §1.3 (quantum
  circuits, controlled-`U`, SWAP), §1.5 (measurement), Example 2.5 (postselection, `1/p₀`).
* M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniversary
  edition (library source `NC`), §2.2.3, §2.2.5, §4.2–4.4: no copy was available, so nothing here
  was checked against it, except as noted for `ryMat`.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers.** The basis labels of an `n`-qubit register are bit strings `x : Fin n → Fin 2`
  (`Qubits n`); wire `ℓ` (from `0`) is de Wolf's qubit `ℓ + 1`. States are vectors of the Mathlib
  inner product space `EuclideanSpace ℂ (Qubits n)` (`State n`), operators are matrices indexed
  by `Qubits n` (`Op n`), acting on states through `Matrix.toEuclideanCLM`. A label encodes the
  integer `toNat x = ∑_ℓ x_ℓ 2^{n-1-ℓ}`: the first wire is the most significant bit (block
  `tensor`; de Wolf §4.5; Lin Lin (1.31), "last index is the fastest changing one").
* **Two registers side by side.** `Qubits (m + n)` is split by `Fin.append`: the first `m` wires
  are the first register. `tensor u v` is `|u⟩ ⊗ |v⟩` in that order.
* **Gates on wires.** `embed w U` applies a `k`-qubit operator `U` to the distinct wires
  `w 0, …, w (k-1)` of an `n`-qubit register and the identity to the others: `U ⊗ I` with the
  wires reordered (block `tensor`).
* **Elementary gates** (block `circuit`): `H`, `X`, the phase gate `R_φ = diag(1, e^{iφ})`
  (de Wolf §1.4; `R_s = R_{2π/2^s}`, de Wolf §4.5), `R_y(θ)`, `SWAP`, and the controlled
  version `ctrl g` of any gate symbol `g`, with matrix `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U` (control on
  the first of its wires). `CNOT = ctrl X`. The set is closed under adjoints, so the inverse of
  an elementary circuit is again elementary.
* **Circuits** are syntax: a list of instructions, each a gate symbol of some alphabet `G` placed
  on distinct wires, in time order (the first instruction acts first). The operator of a circuit
  is `U_K ⋯ U_1` for an interpretation of the symbols. Its gate count is the number of
  instructions, and the count of each kind of gate is computed from the same list. Circuits over
  the elementary alphabet use `Gate.mat`. A later item can add oracle symbols as another alphabet
  whose interpretation is a hypothesis; which controlled or inverse oracle symbols exist is then
  that item's access model (AGENTS.md rule 3).
* **Measurement** is a projective measurement `P` (orthogonal projections summing to `I`,
  de Wolf §1.2.2) on any complex inner product space: outcome `m` has probability `‖P_m φ‖²` and
  leaves the state `P_m φ / ‖P_m φ‖`. Measuring the wires `w` of a register in the computational
  basis is `measProj w`, with `P_a = |a⟩⟨a|` on those wires and `I` elsewhere (de Wolf §1.3).
* **Repeating until success** is a sequence of events `S i` ("run `i` succeeds") on a
  probability space; `runsUntil S ω ∈ ℕ∞` counts the runs up to and including the first success,
  and is `⊤` when no run succeeds.
-/

namespace QCertBench.CIRCUIT

open Matrix MeasureTheory
open scoped Kronecker ENNReal

noncomputable section

/-! ## Registers (block `tensor`) -/

/-- Basis labels of an `n`-qubit register: the bit string `x 0, x 1, …, x (n-1)`, de Wolf's
`b₁ b₂ ⋯ bₙ` (de Wolf §1.3). -/
abbrev Qubits (n : ℕ) : Type := Fin n → Fin 2

/-- The integer that a basis label encodes, first wire most significant:
`k = ∑_ℓ k_ℓ 2^{n-1-ℓ}`, the block `tensor`'s `k = ∑_{ℓ=1}^{n} k_ℓ 2^{n-ℓ}` with wires counted
from `0` (de Wolf §4.5: "`k₁` being the most significant bit"). -/
def toNat {n : ℕ} (x : Qubits n) : ℕ :=
  ∑ ℓ : Fin n, (x ℓ : ℕ) * 2 ^ (n - 1 - (ℓ : ℕ))

/-- States of an `n`-qubit register: `EuclideanSpace ℂ (Qubits n)`, that is `(ℂ²)^{⊗n} ≅ ℂ^{2^n}`
with the standard inner product. Physical states are the unit vectors. -/
abbrev State (n : ℕ) : Type := EuclideanSpace ℂ (Qubits n)

/-- Operators on an `n`-qubit register: complex matrices indexed by basis labels. A matrix `U`
acts on states as `Matrix.toEuclideanCLM U`. -/
abbrev Op (n : ℕ) : Type := Matrix (Qubits n) (Qubits n) ℂ

/-- The operator `U` acting on states: `Matrix.toEuclideanCLM U`, that is `φ ↦ U φ`. -/
def act {n : ℕ} (U : Op n) : State n →L[ℂ] State n :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n) U

/-- The basis state `|x⟩`. -/
def ket {n : ℕ} (x : Qubits n) : State n :=
  EuclideanSpace.single x 1

/-- `|u⟩ ⊗ |v⟩`: the register of `u` on the first `m` wires, that of `v` on the last `n`. -/
def tensor {m n : ℕ} (u : State m) (v : State n) : State (m + n) :=
  WithLp.toLp 2 fun z => u (fun i => z (Fin.castAdd n i)) * v (fun j => z (Fin.natAdd m j))

/-- `embed w U`: the `k`-qubit operator `U` applied to the distinct wires `w 0, …, w (k-1)` of an
`n`-qubit register, and the identity on the other wires. Entry `(x, y)` is `U (x ∘ w) (y ∘ w)`
when `x` and `y` agree off the wires `w`, and `0` otherwise. -/
def embed {k n : ℕ} (w : Fin k ↪ Fin n) (U : Op k) : Op n :=
  Matrix.of fun x y => if ∀ j, (∀ i, w i ≠ j) → x j = y j then U (x ∘ w) (y ∘ w) else 0

/-- `|a⟩⟨a|` on an `m`-qubit register. -/
def proj {m : ℕ} (a : Qubits m) : Op m :=
  Matrix.single a a 1

/-! ## Elementary gates (block `circuit`) -/

/-- A one-qubit operator from its `2 × 2` matrix in the basis `|0⟩, |1⟩`. -/
def op1 (A : Matrix (Fin 2) (Fin 2) ℂ) : Op 1 :=
  Matrix.of fun x y => A (x 0) (y 0)

/-- The Hadamard matrix `H = (1/√2) [[1, 1], [1, -1]]` (de Wolf §1.4). -/
def hadamardMat : Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  !![c, c; c, -c]

/-- The bitflip `X = [[0, 1], [1, 0]]` (de Wolf §1.4). -/
def pauliXMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- The phase gate `R_φ = diag(1, e^{iφ})` (de Wolf §1.4). -/
def phaseMat (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, Complex.exp ((φ : ℂ) * Complex.I)]

/-- The rotation `R_y(θ) = e^{-iθY/2} = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`
(Nielsen–Chuang Eq. (4.5); not checked against a copy, see `ITEM.md`). -/
def ryMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ); (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

/-- `SWAP |a⟩|b⟩ = |b⟩|a⟩` (Lin Lin §1.3): entry `(x, y)` is `1` exactly when `x` is `y` with its
two bits exchanged. -/
def swapMat : Op 2 :=
  Matrix.of fun x y => if x = ![y 1, y 0] then 1 else 0

/-- The controlled version of `U`, `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U`, with the control on the first wire
(block `circuit`; de Wolf §1.4; Lin Lin §1.3). -/
def controlled {k : ℕ} (U : Op k) : Op (1 + k) :=
  reindex (Fin.appendEquiv 1 k) (Fin.appendEquiv 1 k)
    (proj ![0] ⊗ₖ (1 : Op k) + proj ![1] ⊗ₖ U)

/-- Elementary gate symbols, indexed by the number of qubits they act on. -/
inductive Gate : ℕ → Type
  /-- Hadamard. -/
  | H : Gate 1
  /-- Bitflip. -/
  | X : Gate 1
  /-- The phase gate `R_φ`. -/
  | phase (φ : ℝ) : Gate 1
  /-- The rotation `R_y(θ)`. -/
  | Ry (θ : ℝ) : Gate 1
  /-- SWAP of two qubits. -/
  | SWAP : Gate 2
  /-- The controlled version of a gate; its first wire is the control. -/
  | ctrl {k : ℕ} (g : Gate k) : Gate (1 + k)

namespace Gate

/-- The matrix of a gate symbol. -/
def mat : {k : ℕ} → Gate k → Op k
  | _, H => op1 hadamardMat
  | _, X => op1 pauliXMat
  | _, phase φ => op1 (phaseMat φ)
  | _, Ry θ => op1 (ryMat θ)
  | _, SWAP => swapMat
  | _, ctrl g => controlled (mat g)

/-- The adjoint gate symbol: `H† = H`, `X† = X`, `R_φ† = R_{-φ}`, `R_y(θ)† = R_y(-θ)`,
`SWAP† = SWAP`, `(ctrl g)† = ctrl g†`. -/
def adjoint : {k : ℕ} → Gate k → Gate k
  | _, H => H
  | _, X => X
  | _, phase φ => phase (-φ)
  | _, Ry θ => Ry (-θ)
  | _, SWAP => SWAP
  | _, ctrl g => ctrl (adjoint g)

/-- `CNOT`, the controlled bitflip (Lin Lin §1.3: "obtained by setting `U = X`"). -/
abbrev CNOT : Gate 2 := ctrl X

/-- `R_s = diag(1, e^{2πi/2^s})` (de Wolf §4.5), the phase gate with `φ = 2π/2^s`. -/
def R (s : ℕ) : Gate 1 := phase (2 * Real.pi / 2 ^ s)

end Gate

/-! ## Circuits (block `circuit`) -/

/-- One instruction of a circuit on `n` qubits: a gate symbol of arity `k` from the alphabet `G`,
placed on the distinct wires `wires 0, …, wires (k-1)`. -/
structure Instr (G : ℕ → Type) (n : ℕ) where
  /-- The number of qubits the gate acts on. -/
  {arity : ℕ}
  /-- The gate symbol. -/
  gate : G arity
  /-- The wires it acts on, in the gate's own order. -/
  wires : Fin arity ↪ Fin n

/-- A circuit on `n` qubits over the alphabet `G`: its instructions in time order. -/
abbrev Circuit (G : ℕ → Type) (n : ℕ) : Type := List (Instr G n)

/-- The operator of one instruction, for an interpretation `I` of the gate symbols. -/
def Instr.eval {G : ℕ → Type} {n : ℕ} (I : ∀ k, G k → Op k) (i : Instr G n) : Op n :=
  embed i.wires (I i.arity i.gate)

/-- The operator of a circuit, `U_K ⋯ U_2 U_1`: the first instruction acts first. -/
def Circuit.eval {G : ℕ → Type} {n : ℕ} (I : ∀ k, G k → Op k) : Circuit G n → Op n
  | [] => 1
  | i :: C => Circuit.eval I C * i.eval I

/-- The gate count of a circuit: its number of instructions. -/
def Circuit.size {G : ℕ → Type} {n : ℕ} (C : Circuit G n) : ℕ :=
  List.length C

/-- The number of instructions whose gate symbol satisfies `p`. -/
def Circuit.count {G : ℕ → Type} {n : ℕ} (p : ∀ k, G k → Bool) (C : Circuit G n) : ℕ :=
  List.countP (fun i => p i.arity i.gate) C

/-- The inverse circuit: the reversed sequence of adjoint gates (de Wolf §2.1.2), for a map
`adj` that gives each symbol's adjoint symbol. -/
def Circuit.inverse {G : ℕ → Type} {n : ℕ} (adj : ∀ k, G k → G k) (C : Circuit G n) :
    Circuit G n :=
  List.reverse (List.map (fun i => ⟨adj i.arity i.gate, i.wires⟩) C)

/-- The same circuit placed on other wires of a larger register, through `f`. -/
def Circuit.mapWires {G : ℕ → Type} {m n : ℕ} (f : Fin m ↪ Fin n) (C : Circuit G m) :
    Circuit G n :=
  List.map (fun i => ⟨i.gate, i.wires.trans f⟩) C

/-! ## Measurement (block `measure`) -/

section Measurement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {M : Type*}

/-- A projective measurement with outcomes `M` (de Wolf §1.2.2; Lin Lin (1.19)–(1.22)):
orthogonal projections (`P² = P = P†`) that sum to the identity. -/
def IsProjMeas [CompleteSpace E] [Fintype M] (P : M → E →L[ℂ] E) : Prop :=
  (∀ m, IsStarProjection (P m)) ∧ ∑ m, P m = 1

/-- Born rule: the probability of outcome `m` on the state `φ` is `‖P_m φ‖²`. -/
def prob (P : M → E →L[ℂ] E) (φ : E) (m : M) : ℝ :=
  ‖P m φ‖ ^ 2

/-- The state after outcome `m`: `P_m φ / ‖P_m φ‖` (the zero vector when `P_m φ = 0`). -/
def post (P : M → E →L[ℂ] E) (φ : E) (m : M) : E :=
  ((‖P m φ‖ : ℂ))⁻¹ • P m φ

end Measurement

/-- Measuring the wires `w` of an `n`-qubit register in the computational basis: outcome
`a : Qubits m` has the projection `|a⟩⟨a|` on the wires `w`, `⊗ I` on the others (de Wolf §1.3). -/
def measProj {m n : ℕ} (w : Fin m ↪ Fin n) (a : Qubits m) : State n →L[ℂ] State n :=
  act (embed w (proj a))

/-- The number of runs up to and including the first successful one, where `S i` is the event
"run `i` succeeds" (runs counted from `0`); `⊤` if no run succeeds. -/
def runsUntil {Ω : Type*} (S : ℕ → Set Ω) (ω : Ω) : ℕ∞ :=
  ⨅ (i : ℕ) (_ : ω ∈ S i), ((i + 1 : ℕ) : ℕ∞)

end

end QCertBench.CIRCUIT
