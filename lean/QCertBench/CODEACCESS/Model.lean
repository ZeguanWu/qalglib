import QCertBench.AA.Query

/-!
# CODEACCESS: "having the code" for a random variable (shared input model)

Library block `codeaccess` (families MEAN, AE, GRAD), introduced and reviewed with item `KODIST`
(`items/KODIST/ITEM.md`, reading choices R2–R5). It is an access model: this file only defines.
Later items (MEANBOUNDED, MEANSUBG, MEANL2, MEANVAR) import it, so every definition below is part
of KODIST's frozen statement.

## Sources

* R. Kothari, R. O'Donnell, *Mean estimation when you have the source code; or, quantum Monte
  Carlo methods*, arXiv:2208.07544**v1** (library `KO`), §2, pp. 8–10: Definition 2.2
  (synthesizer), (7) `𝒫|0⃗⟩ = ∑_{ω∈Ω} √p(ω) |ω⟩|garbage_ω⟩`; Definition 2.5 ("black-box access to
  controlled-`𝒫` and controlled-`𝒫†`"); Definition 2.7 (a random variable is a function
  `y : Ω → ℝ`); Definition 2.8 (`μ`, `s²`); Definition 2.10 (controlled-`𝒴` and controlled-`𝒴†`
  with `𝒴|ω⟩|0^b⟩|0^c⟩ = |ω⟩|y(ω)⟩|0^c⟩`, (11), "the real range of `y` is encoded using `b`
  bits").
* A. Montanaro, *Quantum speedup of Monte Carlo methods*, arXiv:1504.06987 (library `Mont`), §2.1:
  `𝒜|0ⁿ⟩ = ∑_x α_x |x⟩|ψ_x⟩` with a value `v(x)` on the measured outcome. It is the same form with
  `p(x) = |α_x|²` and the phase of `α_x` moved into the garbage vector.

## Model (each point is a reading choice in `items/KODIST/ITEM.md`)

* **Boxes.** The code is two black boxes of the shared query model (`QCertBench.Query`, item
  `AA`): the synthesizer `P` on `a + g` qubits (the outcome register `Ω = Qubits a` first, then
  `g` garbage qubits) and the value oracle `Y` on `a + (b + c)` qubits (outcome, then `b` value
  bits, then `c` ancillas). Both are universally quantified unitaries, never implemented.
* **Access** (`access`): the inverse and the controlled versions of both boxes, which is what KO
  Definitions 2.5 and 2.10 grant (controlled-`𝒫`, controlled-`𝒫†`, controlled-`𝒴`,
  controlled-`𝒴†`). The query model also allows the box itself, which is controlled-`U` with its
  control set to `|1⟩`.
* **The synthesizer property** (`SynthWith`, `IsSynthesizer`): `P` is unitary, `p` is a probability
  distribution on `Qubits a`, and `P|0⟩ = ∑_ℓ √p(ℓ) |ℓ⟩ ⊗ |garb_ℓ⟩` with unit garbage vectors.
* **The value oracle property** (`IsValueOracle`): `Y` is unitary and
  `Y|ℓ⟩|0^b⟩|0^c⟩ = |ℓ⟩|code ℓ⟩|0^c⟩`; its action on other inputs is arbitrary. The real value is
  `y(ℓ) = dec (code ℓ)` for a decoding `dec : Qubits b → ℝ` (KO's fixed-point encoding), which is
  part of the input's specification and known to the algorithm.
* **Samples** are uses of the code: calls of `P` or `Y` in any of the four forms, counted from the
  program by the query model's `Program.queries` and `Program.calls`.
-/

namespace QCertBench.CODEACCESS

open QCertBench.CIRCUIT QCertBench.Query Matrix

noncomputable section

/-! ## The boxes and their access -/

/-- The two boxes of "the code": the synthesizer `P` and the value oracle `Y`. -/
inductive Box
  /-- The synthesizer `𝒫`. -/
  | P
  /-- The value oracle `𝒴`. -/
  | Y
  deriving DecidableEq

/-- `P` acts on `a + g` qubits (outcome, garbage); `Y` on `a + (b + c)` qubits (outcome, value
bits, ancillas). -/
def size (a g b c : ℕ) : Box → ℕ
  | .P => a + g
  | .Y => a + (b + c)

/-- KO's access (Definitions 2.5 and 2.10): the inverse and the controlled versions of both
boxes. -/
def access : Box → Access :=
  fun _ => ⟨true, true⟩

/-- The boxes' unitaries. -/
def boxes (a g b c : ℕ) (P : Op (a + g)) (Y : Op (a + (b + c))) : ∀ i, Op (size a g b c i)
  | .P => P
  | .Y => Y

/-- Programs on `w` wires that use the code. -/
abbrev CodeProgram (a g b c w : ℕ) : Type :=
  Program Box (size a g b c) access w

/-- The number of samples a program takes: its calls of the code, any box in any form. -/
def samples {a g b c w : ℕ} (Pr : CodeProgram a g b c w) : ℕ :=
  Pr.queries

/-! ## The synthesizer and the value oracle -/

/-- **A synthesizer with given garbage** (KO Definition 2.2, (7)): `P` is unitary, `p` is a
probability distribution on the outcomes `Qubits a`, the garbage vectors are unit vectors, and
`P|0⟩ = ∑_ℓ √p(ℓ) |ℓ⟩ ⊗ |garb_ℓ⟩`. -/
def SynthWith (a g : ℕ) (P : Op (a + g)) (p : Qubits a → ℝ) (garb : Qubits a → State g) : Prop :=
  P ∈ unitaryGroup (Qubits (a + g)) ℂ ∧ (∀ ℓ, 0 ≤ p ℓ) ∧ ∑ ℓ, p ℓ = 1 ∧ (∀ ℓ, ‖garb ℓ‖ = 1) ∧
    act P (ket 0) = ∑ ℓ, ((Real.sqrt (p ℓ) : ℝ) : ℂ) • tensor (ket ℓ) (garb ℓ)

/-- **`P` is a synthesizer for `p`** (KO Definition 2.2): for some unit garbage vectors. -/
def IsSynthesizer (a g : ℕ) (P : Op (a + g)) (p : Qubits a → ℝ) : Prop :=
  ∃ garb : Qubits a → State g, SynthWith a g P p garb

/-- **A value oracle** (KO Definition 2.10, (11)): `Y` is unitary and
`Y|ℓ⟩|0^b⟩|0^c⟩ = |ℓ⟩|code ℓ⟩|0^c⟩` for every outcome `ℓ`. -/
def IsValueOracle (a b c : ℕ) (Y : Op (a + (b + c))) (code : Qubits a → Qubits b) : Prop :=
  Y ∈ unitaryGroup (Qubits (a + (b + c))) ℂ ∧
    ∀ ℓ : Qubits a, act Y (tensor (ket ℓ) (ket 0)) = tensor (ket ℓ) (tensor (ket (code ℓ)) (ket 0))

/-- The random variable `y = dec ∘ code` (KO Definition 2.7). -/
def value {a b : ℕ} (dec : Qubits b → ℝ) (code : Qubits a → Qubits b) : Qubits a → ℝ :=
  fun ℓ => dec (code ℓ)

/-- The mean `μ = 𝔼[y] = ∑_ℓ p(ℓ) y(ℓ)` (KO Definition 2.8). -/
def mean {a : ℕ} (p : Qubits a → ℝ) (y : Qubits a → ℝ) : ℝ :=
  ∑ ℓ, p ℓ * y ℓ

/-- The second moment `s² = 𝔼[y²] = ∑_ℓ p(ℓ) y(ℓ)²` (KO Definition 2.8). -/
def secondMoment {a : ℕ} (p : Qubits a → ℝ) (y : Qubits a → ℝ) : ℝ :=
  ∑ ℓ, p ℓ * y ℓ ^ 2

end

end QCertBench.CODEACCESS
