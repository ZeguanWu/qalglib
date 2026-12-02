import QCertBench.PAULI.Model

/-!
# ONEBITTELE: one-bit teleportation (definitions)

Item `ONEBITTELE` (`items/ONEBITTELE/ITEM.md`), library block `onebittele` (family `TELEPORT`;
also used by `MCALC` and `MBUNIV`). This file only defines; it states and proves nothing.
`QCertBench.ONEBITTELE.Statement` states the item's claims about these definitions. Every
definition below is part of the frozen statement.

## Sources

* M. A. Nielsen, *Cluster-state quantum computation*, arXiv:quant-ph/0504097v2 (library source
  `Nie06`): Eq. (2) (`H`), Eq. (5) (`Z(θ) ≡ exp(−iθZ/2)`), Eq. (8) (the controlled-phase gate),
  §3.1 (`|+⟩`, measurement labels), §3.2, Eqs. (11)–(12), pp. 6–7.
* X. Zhou, D. W. Leung, I. L. Chuang, *Methodology for quantum logic gate constructions*,
  arXiv:quant-ph/0002039v2 (library source `ZLC00`): §II, Facts 1–3, Eqs. (1)–(8), pp. 2–3.

Formulas and circuits were checked against rendered pages (Nie06 pp. 3–4, 6–7; ZLC00 pp. 2–3)
on 2026-11-08.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers, gates, measurement** are CIRCUIT's (accepted): two qubits, labels
  `Qubits 2 = Fin 2 → Fin 2`, wire `0` is the first tensor factor; `tensor u v` is `u ⊗ v` with
  `u` on wire `0`; `controlled U` has its control on the first of its wires; `measProj w` measures
  the wires `w` in the computational basis, outcome `m ∈ {0, 1}` written `![m]`, with CIRCUIT's
  Born rule `prob` and post-measurement state `post`.
* **Qubit numbering.** Nielsen's qubit 1 (the input `|ψ⟩`, measured) is wire `0`, his qubit 2
  (`|+⟩`, the output) is wire `1`. ZLC's "first and second qubits" (initial states `|0⟩` and
  `|ψ⟩`, ZLC p. 2) are wires `0` and `1`: the ancilla is wire `0`, the data qubit (measured) is
  wire `1`.
* **Gates.** `Z` is CIRCUIT's phase gate `R_π = diag(1, e^{iπ})`, which is the Pauli `Z`
  (`Statement.ZRotation`); `CZ = ctrl Z` is Nielsen's controlled-phase gate (Eq. (8)) and ZLC's
  controlled-`Z`; `CNOT = ctrl X`. A gate on given wires is an instruction of CIRCUIT's circuit
  syntax; `wires10` places a two-qubit gate with its first wire (the control) on wire `1`.
* **`Z_θ`** is Nielsen's Eq. (5) literally, `exp(−iθZ/2)` (Mathlib's `NormedSpace.exp` of a
  `2 × 2` matrix). It is not an elementary gate of CIRCUIT: `Z_θ = e^{−iθ/2} R_θ`
  (`Statement.ZRotation`). Eq. (12)'s output `X^m H Z_θ|ψ⟩` holds exactly only with this phase, so
  the box `HZ_θ` of Eq. (12) is the one-qubit unitary `H Z_θ` on wire `0`, not a circuit of
  elementary gates.
* **Classically controlled gates** (ZLC Eq. (4)–(5), (7); Nielsen's `X^m`): after outcome `m`, the
  gate `D` is applied `m` times (`D^m`, with `D^0 = I`) to the post-measurement state.
-/

namespace QCertBench.ONEBITTELE

open Matrix QCertBench.CIRCUIT QCertBench.PAULI

noncomputable section

/-! ## Wires of the two-qubit register -/

/-- Wire `0` of the two-qubit register, as the placement of a one-qubit gate or measurement. -/
def wire0 : Fin 1 ↪ Fin 2 := Fin.castAddEmb 1

/-- Wire `1` of the two-qubit register. -/
def wire1 : Fin 1 ↪ Fin 2 := Fin.natAddEmb 1

/-- A two-qubit gate on wires `(0, 1)`: its first wire (the control) is wire `0`. -/
def wires01 : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)

/-- A two-qubit gate on wires `(1, 0)`: its first wire (the control) is wire `1`. -/
def wires10 : Fin 2 ↪ Fin 2 := (Equiv.swap (0 : Fin 2) 1).toEmbedding

/-! ## Gates and states -/

/-- The Pauli `Z`, CIRCUIT's phase gate `R_π = diag(1, e^{iπ}) = diag(1, −1)`. -/
abbrev Z : Gate 1 := Gate.phase Real.pi

/-- Nielsen's controlled-phase gate (Eq. (8)), ZLC's controlled-`Z`: CIRCUIT's controlled `Z`,
control on the first of its wires. -/
abbrev CZ : Gate 2 := Gate.ctrl Z

/-- Nielsen Eq. (5): `Z(θ) ≡ exp(−iθZ/2)`, with `Z` the Pauli matrix `diag(1, −1)` (PAULI's
`pauliZMat`). Nielsen writes it `Z_θ` in Eq. (12). -/
def zRotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((-(θ : ℂ) * Complex.I / 2) • pauliZMat)

/-- Nielsen §3.1: `|+⟩ ≡ (|0⟩ + |1⟩)/√2`. -/
def plus : State 1 :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0] + ket ![1])

/-- `|−⟩ = (|0⟩ − |1⟩)/√2`, the other state in Nielsen's `α|++⟩ + β|−−⟩` (p. 7). -/
def minus : State 1 :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0] - ket ![1])

/-- The interpretation of CIRCUIT's elementary gate symbols by their matrices. -/
abbrev gm : ∀ k, Gate k → Op k := fun _ g => g.mat

/-- The gate symbol is `CNOT` (CIRCUIT's `ctrl X`). -/
def isCNOT : ∀ k, Gate k → Bool
  | _, .ctrl g =>
    match g with
    | .X => true
    | _ => false
  | _, _ => false

/-! ## Nielsen's circuits (Nie06 §3.2) -/

/-- Nie06 Eq. (11), before the measurement: the controlled-phase gate on qubits 1 and 2, then `H`
on qubit 1 (wire `0`). Qubit 1 is then measured in the computational basis. -/
def nielsen11 : Circuit Gate 2 :=
  [⟨CZ, wires01⟩, ⟨Gate.H, wire0⟩]

/-- Nie06 Eq. (12), before the measurement: the controlled-phase gate, then the box `HZ_θ`, the
one-qubit unitary `H Z_θ`, on qubit 1 (wire `0`). Qubit 1 is then measured in the computational
basis. -/
def nielsen12Op (θ : ℝ) : Op 2 :=
  embed wire0 (op1 (hadamardMat * zRotMat θ)) * embed wires01 CZ.mat

/-! ## Zhou–Leung–Chuang's circuits (ZLC00 §II); wire `0` is the ancilla, wire `1` the data -/

/-- ZLC Eq. (1) (Fact 1): `CNOT` from the data qubit to the ancilla, then `CNOT` from the ancilla
to the data qubit. -/
def zlcEq1 : Circuit Gate 2 :=
  [⟨Gate.CNOT, wires10⟩, ⟨Gate.CNOT, wires01⟩]

/-- ZLC Eq. (3): Eq. (1) with its second `CNOT` written as `H`, controlled-`Z`, `H` (Fact 2): the
`CNOT` from the data qubit to the ancilla, `H` on the data qubit, `Z` on the ancilla controlled by
the data qubit, `H` on the data qubit. -/
def zlcEq3 : Circuit Gate 2 :=
  [⟨Gate.CNOT, wires10⟩, ⟨Gate.H, wire1⟩, ⟨CZ, wires10⟩, ⟨Gate.H, wire1⟩]

/-- ZLC Eq. (3) before its second Hadamard gate. -/
def zlcEq3Pre : Circuit Gate 2 :=
  [⟨Gate.CNOT, wires10⟩, ⟨Gate.H, wire1⟩, ⟨CZ, wires10⟩]

/-- ZLC Eq. (5), Z-teleportation, before the measurement: `CNOT` from the data qubit to the
ancilla, then `H` on the data qubit. The data qubit is then measured with outcome `m`, and `Z^m`
is applied to the ancilla. In the notation of Eq. (8): `A = I`, `E` a `CNOT` with the ancilla as
its target, `B = H`, `D = Z`. -/
def zTele : Circuit Gate 2 :=
  [⟨Gate.CNOT, wires10⟩, ⟨Gate.H, wire1⟩]

/-- ZLC Eq. (7), X-teleportation, before the measurement: `H` on the ancilla, then `CNOT` from the
ancilla to the data qubit. The data qubit is then measured with outcome `m`, and `X^m` is applied
to the ancilla. In the notation of Eq. (8): `A = H`, `E` a `CNOT` with the ancilla as its control,
`B = I`, `D = X`. -/
def xTele : Circuit Gate 2 :=
  [⟨Gate.H, wire0⟩, ⟨Gate.CNOT, wires01⟩]

end

end QCertBench.ONEBITTELE
