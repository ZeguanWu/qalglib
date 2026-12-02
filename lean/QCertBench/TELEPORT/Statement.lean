import QCertBench.TELEPORT.Model

/-!
# TELEPORT: quantum teleportation (statement)

Item `TELEPORT` (`items/TELEPORT/ITEM.md`), library block `teleport`. The definitions are in
`QCertBench.TELEPORT.Model`, whose header records the model. This file states; it proves nothing.
`QCertBench.TELEPORT.Main` proves `statement : Statement`.

## What is stated

Block `teleport` (T), from NC §1.3.7 (Eqs. (1.28)–(1.36), Fig. 1.13, book pp. 26–28) and NC §2.4.3
(Eqs. (2.192)–(2.196), book p. 108). Formulas were checked against rendered pages on 2026-11-08.

* `Locality`: the resources sentence of the block, "one EPR pair, two classical bits, no quantum
  channel", read as a property of the protocol: after the EPR pair is shared, Alice's gates and
  measurement touch only her wires 0 and 1, and Bob's correction touches only his wire 2 and is
  chosen from the two bits alone.
* `AliceOp`, `BobOp`: the operators of the two circuits: `H` on wire 0 after `CNOT` on wires 0, 1;
  and `Z^{m₁}X^{m₂}` on wire 2.
* For every qubit state `α|0⟩ + β|1⟩` with `|α|² + |β|² = 1` (NC §1.2):
  `Eq129`, `Eq130`, `Eq131`, `Eq132` (the printed displays), `BlockForm` (the block's
  `|ψ₂⟩ = ½ ∑ |m₁m₂⟩ ⊗ X^{m₂}Z^{m₁}|ψ⟩`), `Outcomes` ((1.33)–(1.36) with (2.193)–(2.196): each
  outcome has probability `1/4` and leaves `|m₁m₂⟩` times Bob's printed state), `BobState` (the
  block's form: Bob's qubit is `X^{m₂}Z^{m₁}|ψ⟩`), and `Recovery` (after Bob's correction the
  three qubits are `|m₁m₂⟩|ψ⟩`).

"Bob's qubit is in the state `φ`" is read as "the three qubits are in `|m₁m₂⟩ ⊗ φ`", the form of
NC (2.193)–(2.196).
-/

namespace QCertBench.TELEPORT

open QCertBench.CIRCUIT QCertBench.PAULI

noncomputable section

/-! ## Claims about the protocol -/

/-- **No quantum channel** (block (T): "Resources: one EPR pair, two classical bits, no quantum
channel"; NC p. 26: "even in the absence of a quantum communications channel"). The input holds one
EPR pair (`psi0`), and the message is the two bits `m₁`, `m₂` (the arguments of `bobCircuit`).
Every gate of Alice's circuit and her measurement act only on her wires 0 and 1, never on Bob's
wire 2; every gate of Bob's correction acts only on wire 2. -/
def Locality : Prop :=
  (∀ i ∈ aliceCircuit, ∀ j, i.wires j ≠ 2) ∧
  (∀ j, aliceWires j ≠ 2) ∧
  (∀ m₁ m₂ : Fin 2, ∀ i ∈ bobCircuit m₁ m₂, ∀ j, i.wires j = 2)

/-- **Alice's operations** (NC p. 27): "Alice sends her qubits through a CNOT gate", then "She then
sends the first qubit through a Hadamard gate". -/
def AliceOp : Prop :=
  Circuit.eval (fun _ g => g.mat) aliceCircuit =
    embed (wire 0) Gate.H.mat * embed aliceWires Gate.CNOT.mat

/-- **Bob's operation** (NC p. 28): "Bob needs to apply the transformation `Z^{M₁}X^{M₂}` to his
qubit". -/
def BobOp : Prop :=
  ∀ m₁ m₂ : Fin 2, Circuit.eval (fun _ g => g.mat) (bobCircuit m₁ m₂) =
    embed bobWire (op1 (pauliZMat ^ (m₁ : ℕ) * pauliXMat ^ (m₂ : ℕ)))

/-! ## Claims about the states, for one input `α|0⟩ + β|1⟩` -/

/-- **NC (1.29)**: `|ψ₀⟩ = (1/√2)[α|0⟩(|00⟩ + |11⟩) + β|1⟩(|00⟩ + |11⟩)]`. -/
def Eq129 (α β : ℂ) : Prop :=
  psi0 α β = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    (α • tensor (ket ![0]) (ket ![0, 0] + ket ![1, 1]) +
      β • tensor (ket ![1]) (ket ![0, 0] + ket ![1, 1]))

/-- **NC (1.30)**: `|ψ₁⟩ = (1/√2)[α|0⟩(|00⟩ + |11⟩) + β|1⟩(|10⟩ + |01⟩)]`. -/
def Eq130 (α β : ℂ) : Prop :=
  psi1 α β = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    (α • tensor (ket ![0]) (ket ![0, 0] + ket ![1, 1]) +
      β • tensor (ket ![1]) (ket ![1, 0] + ket ![0, 1]))

/-- **NC (1.31)**: `|ψ₂⟩ = ½[α(|0⟩ + |1⟩)(|00⟩ + |11⟩) + β(|0⟩ − |1⟩)(|10⟩ + |01⟩)]`, which is `H`
on the first qubit of `|ψ₁⟩`. -/
def Eq131 (α β : ℂ) : Prop :=
  psi2 α β = act (embed (wire 0) Gate.H.mat) (psi1 α β) ∧
  psi2 α β = (1 / 2 : ℂ) •
    (α • tensor (ket ![0] + ket ![1]) (ket ![0, 0] + ket ![1, 1]) +
      β • tensor (ket ![0] - ket ![1]) (ket ![1, 0] + ket ![0, 1]))

/-- **NC (1.32)** (and (2.192)): `|ψ₂⟩ = ½[|00⟩(α|0⟩ + β|1⟩) + |01⟩(α|1⟩ + β|0⟩)
+ |10⟩(α|0⟩ − β|1⟩) + |11⟩(α|1⟩ − β|0⟩)]`. -/
def Eq132 (α β : ℂ) : Prop :=
  psi2 α β = (1 / 2 : ℂ) •
    (tensor (ket ![0, 0]) (α • ket ![0] + β • ket ![1]) +
      tensor (ket ![0, 1]) (α • ket ![1] + β • ket ![0]) +
      tensor (ket ![1, 0]) (α • ket ![0] - β • ket ![1]) +
      tensor (ket ![1, 1]) (α • ket ![1] - β • ket ![0]))

/-- **Block (T)**, the form of (1.32) in the library:
`|ψ₂⟩ = ½ ∑_{m₁,m₂ ∈ {0,1}} |m₁m₂⟩ ⊗ X^{m₂}Z^{m₁}|ψ⟩`. -/
def BlockForm (α β : ℂ) : Prop :=
  psi2 α β = ∑ m₁ : Fin 2, ∑ m₂ : Fin 2, (1 / 2 : ℂ) •
    tensor (ket ![m₁, m₂]) (act (op1 (pauliXMat ^ (m₂ : ℕ) * pauliZMat ^ (m₁ : ℕ))) (qubit α β))

/-- **NC (1.33)–(1.36) with (2.193)–(2.196)**: measuring Alice's two qubits in the computational
basis gives each outcome `m₁m₂` with probability `1/4`, and leaves the three qubits in
`|m₁m₂⟩ ⊗ |ψ₃(m₁m₂)⟩`, with Bob's printed states `|ψ₃(00)⟩ = α|0⟩ + β|1⟩`,
`|ψ₃(01)⟩ = α|1⟩ + β|0⟩`, `|ψ₃(10)⟩ = α|0⟩ − β|1⟩`, `|ψ₃(11)⟩ = α|1⟩ − β|0⟩`. -/
def Outcomes (α β : ℂ) : Prop :=
  (∀ m₁ m₂ : Fin 2, prob (measProj aliceWires) (psi2 α β) ![m₁, m₂] = 1 / 4) ∧
  psi3 α β 0 0 = tensor (ket ![0, 0]) (α • ket ![0] + β • ket ![1]) ∧
  psi3 α β 0 1 = tensor (ket ![0, 1]) (α • ket ![1] + β • ket ![0]) ∧
  psi3 α β 1 0 = tensor (ket ![1, 0]) (α • ket ![0] - β • ket ![1]) ∧
  psi3 α β 1 1 = tensor (ket ![1, 1]) (α • ket ![1] - β • ket ![0])

/-- **Block (T)**: after outcome `m₁m₂`, Bob's qubit is in `X^{m₂}Z^{m₁}|ψ⟩`, that is, the three
qubits are in `|m₁m₂⟩ ⊗ X^{m₂}Z^{m₁}|ψ⟩`. -/
def BobState (α β : ℂ) : Prop :=
  ∀ m₁ m₂ : Fin 2, psi3 α β m₁ m₂ =
    tensor (ket ![m₁, m₂]) (act (op1 (pauliXMat ^ (m₂ : ℕ) * pauliZMat ^ (m₁ : ℕ))) (qubit α β))

/-- **NC p. 28, block (T)**: after Bob's correction for the outcome `m₁m₂` he holds `|ψ⟩`: the three
qubits are in `|m₁m₂⟩ ⊗ |ψ⟩` (NC Fig. 1.13's `|ψ₄⟩`). -/
def Recovery (α β : ℂ) : Prop :=
  ∀ m₁ m₂ : Fin 2, psi4 α β m₁ m₂ = tensor (ket ![m₁, m₂]) (qubit α β)

/-- The statement of item `TELEPORT`: the claims about the protocol, and the claims about the
states for every qubit state `α|0⟩ + β|1⟩`, `|α|² + |β|² = 1` (NC §1.2, p. 13). -/
def Statement : Prop :=
  Locality ∧ AliceOp ∧ BobOp ∧
  ∀ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
    Eq129 α β ∧ Eq130 α β ∧ Eq131 α β ∧ Eq132 α β ∧ BlockForm α β ∧
    Outcomes α β ∧ BobState α β ∧ Recovery α β

end

end QCertBench.TELEPORT
