import QCertBench.PAULI.Model

/-!
# TELEPORT: quantum teleportation (definitions)

Item `TELEPORT` (`items/TELEPORT/ITEM.md`), library block `teleport` (family `TELEPORT`), which
uses blocks `circuit` and `measure`. This file only defines; `QCertBench.TELEPORT.Statement`
states the item's claims about these definitions. Both files are frozen.

## Source

M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniversary
edition (library source `NC`):
* §1.3.7, Eqs. (1.28)–(1.36) and Fig. 1.13, book pp. 26–28 (PDF pp. 54–56): the protocol;
* §2.4.3, Eqs. (2.192)–(2.196), book p. 108 (PDF p. 136): the post-measurement states with their
  probabilities `1/4`;
* §1.2, book p. 13: a qubit state `α|0⟩ + β|1⟩` has `|α|² + |β|² = 1`.

Formulas checked against rendered pages of a local copy on 2026-11-08.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers, gates and measurement are CIRCUIT's** (`QCertBench.CIRCUIT.Model`): three qubits
  (`State 3`), the elementary gates `Gate.CNOT` (control on its first wire), `Gate.H`, `Gate.X`
  and `Gate.phase`, placed with `embed`; circuits are `Circuit Gate 3` in time order; Alice's
  measurement is `measProj`, with the Born rule `prob` and the post-measurement state `post`.
  PAULI's `pauliZMat` and `wire` are reused.
* **Wires.** NC's qubit `k` (Fig. 1.13, counted from the top line) is wire `k - 1`: wire 0 holds
  `|ψ⟩`, wire 1 is Alice's half of the EPR pair, wire 2 is Bob's. NC p. 27: "the first two qubits
  (on the left) belong to Alice, and the third qubit to Bob". In CIRCUIT the first wire is the
  leftmost tensor factor, so NC's `|abc⟩` is `ket ![a, b, c]` and `|ψ⟩|β₀₀⟩` is
  `tensor |ψ⟩ |β₀₀⟩`.
* **Outcome bits.** Alice measures wires 0 and 1 together in the computational basis
  (`measProj aliceWires`). The outcome `![m₁, m₂]` reads `m₁` on wire 0 (NC's `M₁`) and `m₂` on
  wire 1 (NC's `M₂`), so NC's `|m₁m₂⟩` is `ket ![m₁, m₂]`.
* **NC's `Z`** is PAULI's `pauliZMat = diag(1, -1)`. In Bob's circuit it is CIRCUIT's elementary
  phase gate `R_π = diag(1, e^{iπ})` (`zGate`); the statement shows that Bob's circuit has the
  matrix `Z^{m₁}X^{m₂}`.
* **Bob's correction** is a circuit chosen from the two bits alone: `X` if `m₂ = 1`, then `Z` if
  `m₁ = 1` (Fig. 1.13: `X^{M₂}` before `Z^{M₁}`; p. 28: "first an X and then a Z gate"), on
  wire 2 only. The protocol (`aliceCircuit`, `aliceWires`, `bobCircuit`) is defined before, and
  without, the amplitudes `α`, `β`.
-/

namespace QCertBench.TELEPORT

open QCertBench.CIRCUIT QCertBench.PAULI

noncomputable section

/-! ## States -/

/-- NC §1.3.7: the state to be teleported, `|ψ⟩ = α|0⟩ + β|1⟩`. -/
def qubit (α β : ℂ) : State 1 :=
  α • ket ![0] + β • ket ![1]

/-- NC Fig. 1.12 and (1.27): the EPR pair `|β₀₀⟩ = (|00⟩ + |11⟩)/√2`. -/
def bell00 : State 2 :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0, 0] + ket ![1, 1])

/-! ## The protocol (NC Fig. 1.13) -/

/-- Alice's wires, in this order: wire 0 (NC's qubit 1, the input `|ψ⟩`) and wire 1 (NC's
qubit 2, her half of the EPR pair). They are the two top lines of Fig. 1.13. -/
def aliceWires : Fin 2 ↪ Fin 3 :=
  ⟨![0, 1], fun a b h => by fin_cases a <;> fin_cases b <;> simp_all⟩

/-- Bob's wire: wire 2 (NC's qubit 3), the bottom line of Fig. 1.13. -/
def bobWire : Fin 1 ↪ Fin 3 :=
  wire 2

/-- NC's `Z = diag(1, -1)` as an elementary gate of CIRCUIT: the phase gate `R_π`. -/
def zGate : Gate 1 :=
  Gate.phase Real.pi

/-- Alice's circuit (Fig. 1.13; (1.30)–(1.31)): `CNOT` with control wire 0 and target wire 1, then
`H` on wire 0. -/
def aliceCircuit : Circuit Gate 3 :=
  [⟨Gate.CNOT, aliceWires⟩, ⟨Gate.H, wire 0⟩]

/-- Bob's correction for Alice's bits `m₁` (wire 0) and `m₂` (wire 1) (Fig. 1.13; p. 28): `X` on
his wire if `m₂ = 1`, then `Z` on his wire if `m₁ = 1`. -/
def bobCircuit (m₁ m₂ : Fin 2) : Circuit Gate 3 :=
  (if m₂ = 1 then [⟨Gate.X, bobWire⟩] else []) ++ (if m₁ = 1 then [⟨zGate, bobWire⟩] else [])

/-! ## The states of Fig. 1.13 -/

/-- (1.28): the input `|ψ₀⟩ = |ψ⟩|β₀₀⟩`. -/
def psi0 (α β : ℂ) : State 3 :=
  tensor (qubit α β) bell00

/-- (1.30): `|ψ₁⟩`, after Alice's `CNOT`. -/
def psi1 (α β : ℂ) : State 3 :=
  act (embed aliceWires Gate.CNOT.mat) (psi0 α β)

/-- (1.31): `|ψ₂⟩`, after Alice's circuit. -/
def psi2 (α β : ℂ) : State 3 :=
  act (Circuit.eval (fun _ g => g.mat) aliceCircuit) (psi0 α β)

/-- Fig. 1.13's `|ψ₃⟩`: the state of the three qubits after Alice's outcome `m₁m₂`. -/
def psi3 (α β : ℂ) (m₁ m₂ : Fin 2) : State 3 :=
  post (measProj aliceWires) (psi2 α β) ![m₁, m₂]

/-- Fig. 1.13's `|ψ₄⟩`: the state of the three qubits after Bob's correction for `m₁m₂`. -/
def psi4 (α β : ℂ) (m₁ m₂ : Fin 2) : State 3 :=
  act (Circuit.eval (fun _ g => g.mat) (bobCircuit m₁ m₂)) (psi3 α β m₁ m₂)

end

end QCertBench.TELEPORT
