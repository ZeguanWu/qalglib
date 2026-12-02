import QCertBench.ONEBITTELE.Model

/-!
# ONEBITTELE: one-bit teleportation (statement)

Item `ONEBITTELE` (`items/ONEBITTELE/ITEM.md`), library block `onebittele`. The definitions are in
`QCertBench.ONEBITTELE.Model`, whose header records the model. This file states; it proves nothing.
`QCertBench.ONEBITTELE.Main` proves `statement : Statement`.

## What is stated

* `CZAction`, `ZRotation`: the gates as Nielsen defines them (Nie06 Eqs. (5), (8)).
* `Nielsen11`, `Nielsen12`: Nielsen's one-bit teleportation and its `HZ_θ` form (Nie06 §3.2,
  Eqs. (11)–(12), with the proofs on p. 7).
* `Fact1`, `Fact2`, `Fact3`, `Disentangled`: the facts and the step of ZLC00 §II from which
  Zhou–Leung–Chuang derive their circuits. ZLC state Facts 1–3 without proof and assert the
  disentanglement (library issue TELE-1); here they are claims, proved in this item (AGENTS.md
  rule 4).
* `ZTeleport`, `XTeleport`: Z-teleportation (ZLC Eq. (5)) and X-teleportation (ZLC Eq. (7)).

"Leaves `X^m H|ψ⟩` on qubit 2" is read as: the post-measurement state of the two qubits is
`|m⟩ ⊗ X^m H|ψ⟩`, the measured qubit being in its basis state `|m⟩`. ZLC's "the ancilla then holds
`|ψ⟩`" is read the same way, `|ψ⟩ ⊗ |m⟩`. Outcome probabilities are stated where the source states
them (Nielsen, `1/2`); ZLC state none.
-/

namespace QCertBench.ONEBITTELE

open Matrix QCertBench.CIRCUIT QCertBench.PAULI

noncomputable section

/-- **Nie06 Eq. (8)**: the controlled-phase gate acts as `|x, y⟩ ↦ (−1)^{xy}|x, y⟩`, and it is the
same gate whichever qubit is drawn as the control (Eq. (8)'s picture; ZLC Eq. (3) draws it with
the control on the data qubit). -/
def CZAction : Prop :=
  (∀ x y : Fin 2, act CZ.mat (ket ![x, y]) = ((-1 : ℂ) ^ ((x : ℕ) * (y : ℕ))) • ket ![x, y]) ∧
  embed wires10 CZ.mat = embed wires01 CZ.mat

/-- **Nie06 Eq. (5)** and the relation to CIRCUIT's phase gate. The gate `Z = R_π` is the Pauli
matrix `diag(1, −1)`; `Z(θ) = exp(−iθZ/2) = diag(e^{−iθ/2}, e^{iθ/2})`; and `Z(θ) = e^{−iθ/2} R_θ`,
so `Z(θ)` and CIRCUIT's `R_θ` differ by a global phase (library issue TELE-2). -/
def ZRotation : Prop :=
  Z.mat = op1 pauliZMat ∧
  ∀ θ : ℝ,
    zRotMat θ = !![Complex.exp (-(θ : ℂ) * Complex.I / 2), 0;
      0, Complex.exp ((θ : ℂ) * Complex.I / 2)] ∧
    zRotMat θ = Complex.exp (-(θ : ℂ) * Complex.I / 2) • phaseMat θ

/-- **Nie06 Eq. (11)**, with its proof on p. 7. Put `|ψ⟩` on qubit 1 and `|+⟩` on qubit 2, apply the
controlled-phase gate and then `H` to qubit 1. The state is then `α|++⟩ + β|−−⟩` for
`|ψ⟩ = α|0⟩ + β|1⟩`, which is `(|0⟩ ⊗ H|ψ⟩ + |1⟩ ⊗ XH|ψ⟩)/√2`. For a qubit state `|ψ⟩` (a unit
vector), measuring qubit 1 in the computational basis gives each outcome `m ∈ {0, 1}` with
probability `1/2` and leaves the two qubits in `|m⟩ ⊗ X^m H|ψ⟩`. -/
def Nielsen11 : Prop :=
  ∀ ψ : State 1,
    act (Circuit.eval gm nielsen11) (tensor ψ plus) =
        ψ ![0] • tensor plus plus + ψ ![1] • tensor minus minus ∧
    act (Circuit.eval gm nielsen11) (tensor ψ plus) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (tensor (ket ![0]) (act Gate.H.mat ψ) +
          tensor (ket ![1]) (act (Gate.X.mat * Gate.H.mat) ψ)) ∧
    (‖ψ‖ = 1 → ∀ m : Fin 2,
      prob (measProj wire0) (act (Circuit.eval gm nielsen11) (tensor ψ plus)) ![m] = 1 / 2 ∧
      post (measProj wire0) (act (Circuit.eval gm nielsen11) (tensor ψ plus)) ![m] =
        tensor (ket ![m]) (act (Gate.X.mat ^ (m : ℕ) * Gate.H.mat) ψ))

/-- **Nie06 Eq. (12)**, with its proof on p. 7. `Z_θ` on qubit 1 commutes with the controlled-phase
gate, so the circuit with the box `HZ_θ` in place of `H` gives what Eq. (11)'s circuit gives on the
input `Z_θ|ψ⟩`. For a qubit state `|ψ⟩`, measuring qubit 1 gives each outcome `m` with probability
`1/2` and leaves `|m⟩ ⊗ X^m H Z_θ|ψ⟩`. -/
def Nielsen12 : Prop :=
  ∀ θ : ℝ,
    embed wire0 (op1 (zRotMat θ)) * embed wires01 CZ.mat =
        embed wires01 CZ.mat * embed wire0 (op1 (zRotMat θ)) ∧
    ∀ ψ : State 1,
      act (nielsen12Op θ) (tensor ψ plus) =
          act (Circuit.eval gm nielsen11) (tensor (act (op1 (zRotMat θ)) ψ) plus) ∧
      (‖ψ‖ = 1 → ∀ m : Fin 2,
        prob (measProj wire0) (act (nielsen12Op θ) (tensor ψ plus)) ![m] = 1 / 2 ∧
        post (measProj wire0) (act (nielsen12Op θ) (tensor ψ plus)) ![m] =
          tensor (ket ![m]) (act (Gate.X.mat ^ (m : ℕ) * Gate.H.mat * op1 (zRotMat θ)) ψ))

/-- **ZLC00 Fact 1, Eq. (1)**: two `CNOT` gates swap an unknown qubit state with `|0⟩`:
`|0⟩ ⊗ |ψ⟩ ↦ |ψ⟩ ⊗ |0⟩`. -/
def Fact1 : Prop :=
  ∀ ψ : State 1, act (Circuit.eval gm zlcEq1) (tensor (ket ![0]) ψ) = tensor ψ (ket ![0])

/-- **ZLC00 Fact 2, Eqs. (2)–(3)**: `X = HZH`; then Eq. (1) is equivalent to Eq. (3) (the two
circuits have the same operator). -/
def Fact2 : Prop :=
  Gate.X.mat = Gate.H.mat * Z.mat * Gate.H.mat ∧
  Circuit.eval gm zlcEq3 = Circuit.eval gm zlcEq1

/-- **ZLC00 Fact 3, Eq. (4)**: a quantum-controlled gate can be replaced by a classically
controlled one when the control qubit is measured. For a one-qubit unitary `U` on wire `0`
controlled by wire `1`, and any state, measuring wire `1` after the controlled gate gives each
outcome `m` with the same probability as measuring it before, and the state `U^m` applied to the
state left by measuring before. -/
def Fact3 : Prop :=
  ∀ U : Op 1, U ∈ unitaryGroup (Qubits 1) ℂ → ∀ (φ : State 2) (m : Fin 2),
    prob (measProj wire1) (act (embed wires10 (controlled U)) φ) ![m] =
        prob (measProj wire1) φ ![m] ∧
    post (measProj wire1) (act (embed wires10 (controlled U)) φ) ![m] =
        act (embed wire0 (U ^ (m : ℕ))) (post (measProj wire1) φ ![m])

/-- **ZLC00 p. 2**: "In Eq. (3), the two qubits are disentangled before the second Hadamard gate.
Therefore, the second qubit can be measured before the second Hadamard gate without affecting the
unknown state in the first qubit." On the input `|0⟩ ⊗ |ψ⟩`, the state before the second Hadamard
gate is `|ψ⟩ ⊗ |+⟩`; for a qubit state `|ψ⟩`, measuring the data qubit there leaves `|ψ⟩ ⊗ |m⟩`. -/
def Disentangled : Prop :=
  ∀ ψ : State 1,
    act (Circuit.eval gm zlcEq3Pre) (tensor (ket ![0]) ψ) = tensor ψ plus ∧
    (‖ψ‖ = 1 → ∀ m : Fin 2,
      post (measProj wire1) (act (Circuit.eval gm zlcEq3Pre) (tensor (ket ![0]) ψ)) ![m] =
        tensor ψ (ket ![m]))

/-- **ZLC00 Eq. (5), Z-teleportation.** The circuit uses one `CNOT` and only one qubit for the
ancilla (the register is the ancilla and the data qubit). On `|0⟩ ⊗ |ψ⟩` with `|ψ⟩` a qubit state,
measuring the data qubit with outcome `m` and applying `Z^m` to the ancilla leaves `|ψ⟩ ⊗ |m⟩`:
the ancilla holds `|ψ⟩`, whatever the outcome. -/
def ZTeleport : Prop :=
  zTele.count isCNOT = 1 ∧
  ∀ ψ : State 1, ‖ψ‖ = 1 → ∀ m : Fin 2,
    act (embed wire0 (Z.mat ^ (m : ℕ)))
        (post (measProj wire1) (act (Circuit.eval gm zTele) (tensor (ket ![0]) ψ)) ![m]) =
      tensor ψ (ket ![m])

/-- **ZLC00 Eq. (7), X-teleportation.** On `|0⟩ ⊗ |ψ⟩` with `|ψ⟩` a qubit state, measuring the data
qubit with outcome `m` and applying `X^m` to the ancilla leaves `|ψ⟩ ⊗ |m⟩`. -/
def XTeleport : Prop :=
  ∀ ψ : State 1, ‖ψ‖ = 1 → ∀ m : Fin 2,
    act (embed wire0 (Gate.X.mat ^ (m : ℕ)))
        (post (measProj wire1) (act (Circuit.eval gm xTele) (tensor (ket ![0]) ψ)) ![m]) =
      tensor ψ (ket ![m])

/-- The statement of item `ONEBITTELE`. -/
def Statement : Prop :=
  CZAction ∧ ZRotation ∧ Nielsen11 ∧ Nielsen12 ∧
  Fact1 ∧ Fact2 ∧ Fact3 ∧ Disentangled ∧ ZTeleport ∧ XTeleport

end

end QCertBench.ONEBITTELE
