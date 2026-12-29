import QAlgLib.STABSIM.Model
import QAlgLib.GKWLOWER.Statement

/-!
# AGCLIFF: the number of stabilizer circuits up to equivalence, from Aaronson–Gottesman Lemma 5 (statement)

Item `AGCLIFF` (`items/AGCLIFF/ITEM.md`), family `USYN`: the number of Clifford unitaries up to a
global phase, which item `GKWLOWER` needs as its condition `CliffordCount`. This file states; it
proves nothing.

## Source

S. Aaronson, D. Gottesman, *Improved simulation of stabilizer circuits*, arXiv:quant-ph/0406196v5
(18 Jun 2008, library source `AG04`):
* §VI, pp. 8–9: the definition of equivalent unitary stabilizer circuits, the sentence after it
  ("By linearity, it is easy to see …"), and Lemma 5 with its proof;
* §VI, p. 10, after Corollary 9: "there are `2^{Θ(n²)}` distinct stabilizer circuits on `n` qubits",
  printed without a proof ("easily seen");
* §III, p. 4: the tableau, its `2n(2n + 1)` bits, the standard initial tableau and the algorithm,
  which item `STABSIM` formalized;
* §II, p. 3: stabilizer circuits and stabilizer states.

Formulas checked against rendered pages (pp. 3, 4, 8, 9, 10, 15) on 2026-12-14.

## Model

* **Unitary stabilizer circuits** are item `PAULI`'s `Circuit CliffordGate n`: Hadamard,
  `P = diag(1, i)` and CNOT gates on any wires, in time order. `cliffordOp C` is the operator of `C`,
  and `act (cliffordOp C) ψ` is AG04's `C(|ψ⟩)`, the state when `C` is applied to `|ψ⟩`.
* **Stabilizer states** (AG04 p. 3: the states that a stabilizer circuit, which may measure, makes
  from `|0⟩^{⊗n}`) are item `PAULI`'s `IsStabilizerRunState` (AG04 Theorem 1 (ii)), up to a global
  phase. Such a state is a unit vector.
* **The final tableau** of a circuit is item `STABSIM`'s: the tableau that AG04 §III's algorithm
  (`simulate`) leaves after the gates of the circuit, started from the standard initial tableau
  (`initMachine n`, whose tableau `initTableau n` has `x_ij = δ_ij`, `z_ij = δ_(i−n)j`, `r_i = 0`).
  A tableau (`STABSIM.Tableau n`) holds `2n` rows of `2n + 1` bits.
* **Equivalent circuits** (`ITEM.md`, R2). AG04 calls `C₁` and `C₂` equivalent when `C₁(|ψ⟩)` equals
  `C₂(|ψ⟩)` for all stabilizer states `|ψ⟩`. Here they are equal up to one global phase: some `c`
  with `|c| = 1` has `C₁(|ψ⟩) = c · C₂(|ψ⟩)` for every stabilizer state `|ψ⟩`. With exact equality
  Lemma 5 is false: a circuit whose operator is `−I` has the final tableau of the empty circuit
  (`Sanity.lean`).

## Claims

* `CircuitCount`: **the target**, AG04's count (p. 10) in its upper half: at most `2^{2n(2n+1)}` unitary
  stabilizer circuits on `n` qubits up to equivalence. AG04 prints `2^{Θ(n²)}` without a proof; the
  upper half follows from Lemma 5 and the size of a tableau (item `STABSIM`'s `TableauBits`), whose
  `2n(2n + 1)` bits give the exponent. The lower half is left out (`ITEM.md`, AGCLIFF-3).
* `Lemma5`: AG04 Lemma 5, the proved result the count rests on: two unitary stabilizer circuits are
  equivalent if and only if their final tableaus are equal.
* `AllStates`: the sentence before Lemma 5: equivalent circuits act alike on every state, not only on
  stabilizer states, up to one global phase.
* `CliffordUnitaryCount`: at most `2^{2K(2K+1)}` elements of item `PAULI`'s Clifford group up to a
  scalar factor. Not printed in AG04: a routine consequence of the claims above with item `PAULI`'s
  `CliffordGeneration` (Got98 §III).
* `QAlgLib.GKWLOWER.CliffordCount` and `QAlgLib.GKWLOWER.Theorem_4_3_restricted`: item `GKWLOWER`'s
  condition and target, as frozen in `QAlgLib.GKWLOWER.Statement`. Routine consequences.
-/

namespace QAlgLib.AGCLIFF

open Matrix QAlgLib.CIRCUIT QAlgLib.PAULI
open QAlgLib.STABSIM (Tableau StabInstr simulate initMachine)

noncomputable section

variable {n : ℕ}

/-- **The final tableau** of a unitary stabilizer circuit (AG04 §VI, p. 9: the final tableau "when we
run them on the standard initial tableau"): the tableau that AG04 §III's algorithm, item `STABSIM`'s
`simulate`, leaves after the gates of `C` in order, started from the standard initial tableau
(`initMachine n`). A unitary circuit has no measurement, so the algorithm takes no random bit and
does not use the scratch row. -/
def finalTableau (C : Circuit CliffordGate n) : Tableau n :=
  (simulate (C.map StabInstr.gate) [] (initMachine n)).val.2.tab

/-- **Equivalent circuits** (AG04 §VI, p. 8), read with one global phase (`ITEM.md`, R2): some `c`
with `|c| = 1` has `C₁(|ψ⟩) = c · C₂(|ψ⟩)` for every stabilizer state `|ψ⟩` (AG04 p. 3; item `PAULI`'s
`IsStabilizerRunState`). -/
def Equivalent (C₁ C₂ : Circuit CliffordGate n) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ ψ : State n, IsStabilizerRunState ψ →
    act (cliffordOp C₁) ψ = c • act (cliffordOp C₂) ψ

/-- **AG04 Lemma 5** (§VI, p. 9): two unitary stabilizer circuits on `n` qubits are equivalent if and
only if their final tableaus are equal. The target, `CircuitCount`, rests on it. -/
def Lemma5 : Prop :=
  ∀ (n : ℕ) (C₁ C₂ : Circuit CliffordGate n),
    Equivalent C₁ C₂ ↔ finalTableau C₁ = finalTableau C₂

/-- **AG04 §VI, pp. 8–9, the sentence before Lemma 5** ("By linearity, it is easy to see …"):
equivalent circuits behave identically on all states, not only on stabilizer states, up to one
global phase. -/
def AllStates : Prop :=
  ∀ (n : ℕ) (C₁ C₂ : Circuit CliffordGate n), Equivalent C₁ C₂ →
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ ψ : State n, act (cliffordOp C₁) ψ = c • act (cliffordOp C₂) ψ

/-- **The target: the number of unitary stabilizer circuits up to equivalence** (AG04 §VI, p. 10,
after Corollary 9: "there are `2^{Θ(n²)}` distinct stabilizer circuits on `n` qubits", printed without
a proof), in its upper half: for every `n` there are `m ≤ 2^{2n(2n+1)}` circuits
`D 0, …, D (m − 1)` such that every unitary stabilizer circuit on `n` qubits is equivalent to one of
them. "Distinct" is read as not equivalent (`Equivalent`). `2^{2n(2n+1)}` is the number of tableaus
(AG04 §III, p. 4: `2n(2n + 1)` bits); the bound follows from Lemma 5 (p. 9: "a one-to-one
correspondence between circuits and tableaus"). The lower half, `2^{Ω(n²)}`, is not stated. -/
def CircuitCount : Prop :=
  ∀ n : ℕ, ∃ (m : ℕ) (D : Fin m → Circuit CliffordGate n), m ≤ 2 ^ (2 * n * (2 * n + 1)) ∧
    ∀ C : Circuit CliffordGate n, ∃ i, Equivalent C (D i)

/-- **The number of Clifford unitaries up to a scalar factor**, for item `PAULI`'s Clifford group
(the normalizer of the Pauli group in `U(2^K)`, which holds every global phase): for every `K`, some
set of at most `2^{2K(2K+1)}` unitaries on `K` qubits contains every Clifford unitary up to a scalar
factor. Not printed in AG04: it follows from `CircuitCount` and `AllStates`, since by item `PAULI`'s
`CliffordGeneration` every element of the group is a global phase times the operator of a unitary
stabilizer circuit. -/
def CliffordUnitaryCount : Prop :=
  ∀ K : ℕ, ∃ S : Finset (UOp K), S.card ≤ 2 ^ (2 * K * (2 * K + 1)) ∧
    ∀ C ∈ cliffordGroup K, ∃ D ∈ S, ∃ z : ℂ, (C : Op K) = z • (D : Op K)

/-- **The claims of item `AGCLIFF`**: AG04 Lemma 5, the sentence before it, the two counts (the first,
`CircuitCount`, is the target), and item `GKWLOWER`'s condition `CliffordCount` and target
`Theorem_4_3_restricted`, both as frozen in `QAlgLib.GKWLOWER.Statement`. -/
def Statement : Prop :=
  Lemma5 ∧ AllStates ∧ CircuitCount ∧ CliffordUnitaryCount ∧
    QAlgLib.GKWLOWER.CliffordCount ∧ QAlgLib.GKWLOWER.Theorem_4_3_restricted

end

end QAlgLib.AGCLIFF
