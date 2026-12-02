import QCertBench.BLOCKENC.Model

/-!
# OAA2D: the two-dimensional subspace lemma (statement)

Item `OAA2D` (`items/OAA2D/ITEM.md`), library block `oaa2d`. This file defines and states; it
proves nothing. `QCertBench.OAA2D.Main` states `statement : Statement`, which step 3 proves.

## Source

D. W. Berry, A. M. Childs, R. Cleve, R. Kothari, R. D. Somma, *Exponential improvement in precision
for simulating sparse Hamiltonians*, arXiv:1312.1414v2 (library source `BCCKS`, registry key
`arxiv:1312.1414`), §3, PDF pp. 9–10, checked against rendered pages on 2026-10-31.

**Lemma 3.7 (2D Subspace Lemma).** "Let `U` and `V` be unitary matrices on `μ + n` qubits and `n`
qubits, respectively, and let `p ∈ (0, 1)`. Suppose that for any `n`-qubit state `|ψ⟩`,

  `U|0^μ⟩|ψ⟩ = √p |0^μ⟩V|ψ⟩ + √(1 − p) |Φ^⊥⟩`,   (8)

where `|Φ^⊥⟩` is an `(μ + n)`-qubit state that depends on `|ψ⟩` and satisfies `Π|Φ^⊥⟩ = 0`, where
`Π := |0^μ⟩⟨0^μ| ⊗ 𝟙`. Then the state `|Ψ^⊥⟩` defined by the equation

  `U|Ψ^⊥⟩ := √(1 − p) |0^μ⟩V|ψ⟩ − √p |Φ^⊥⟩`   (9)

is orthogonal to `|Ψ⟩ := |0^μ⟩|ψ⟩` and satisfies `Π|Ψ^⊥⟩ = 0`."

The proof's operator: `Q := (⟨0^μ| ⊗ 𝟙)U†ΠU(|0^μ⟩ ⊗ 𝟙)` (12), with
`⟨ψ|Q|ψ⟩ = ‖ΠU|0^μ⟩|ψ⟩‖² = … = p` (13), "so `Q = p𝟙`".

The library block calls the ancilla count `ℓ`; the source's `ℓ` is the iteration count of Lemma 3.6,
and its ancilla count is `μ`, which is used here. The block writes `Q = ΠU†ΠUΠ` and `Q = pΠ`: that
operator is the source's `Q` put back on `μ + n` qubits, and both forms are stated (issue OAA-2).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers** are CIRCUIT's, ancilla on the first `μ` wires, system on the last `n`, as in
  BLOCKENC: `U : Op (μ + n)`, `V : Op n`, `|0^μ⟩|ψ⟩ = tensor (ket 0) ψ`.
* **`Π`** is BLOCKENC's `zeroProj μ n`, and `|0^μ⟩ ⊗ 𝟙` is BLOCKENC's `zeroIn μ n`.
* **"State"** is a unit vector: `ψ` in the hypothesis and in the conclusion, `Φ^⊥` in (8), as the
  source says. `norm_of_split` in `QCertBench.OAA2D.Sanity` shows that the unit norm of `Φ^⊥` follows
  from the rest.
* **`p`** is chosen before `ψ`, so it is the same for every state (issue OAA-1). `Φ^⊥` is chosen
  after `ψ`. Both endpoints `p = 0` and `p = 1` are outside, as printed.
* **"The state defined by the equation"** is stated as existence and uniqueness of a solution of
  (9), and the claims hold for that solution; it is a unit vector, as "state" says.

Later items (`oaa`, `roaa`, the LCU and Taylor-series lines) use `Setup`, `IsSplit`, `IsComplement`
and the lemmas of `QCertBench.OAA2D.Basic`.
-/

namespace QCertBench.OAA2D

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped InnerProductSpace

noncomputable section

variable {μ n : ℕ}

/-- **BCCKS (8) with `Π|Φ^⊥⟩ = 0`**, for one state `ψ`: `Φ` is a state with `Π|Φ⟩ = 0` and
`U|0^μ⟩|ψ⟩ = √p |0^μ⟩V|ψ⟩ + √(1 − p) |Φ⟩`. -/
def IsSplit (U : Op (μ + n)) (V : Op n) (p : ℝ) (ψ : State n) (Φ : State (μ + n)) : Prop :=
  ‖Φ‖ = 1 ∧ act (zeroProj μ n) Φ = 0 ∧
    act U (tensor (ket 0) ψ) =
      ((Real.sqrt p : ℝ) : ℂ) • tensor (ket 0) (act V ψ) + ((Real.sqrt (1 - p) : ℝ) : ℂ) • Φ

/-- **The hypotheses of BCCKS Lemma 3.7**: `U` and `V` are unitary, `p ∈ (0, 1)`, and for any state
`ψ` there is a state `Φ` as in (8). `p` does not depend on `ψ`; `Φ` does. -/
def Setup (U : Op (μ + n)) (V : Op n) (p : ℝ) : Prop :=
  U ∈ unitaryGroup (Qubits (μ + n)) ℂ ∧ V ∈ unitaryGroup (Qubits n) ℂ ∧ 0 < p ∧ p < 1 ∧
    ∀ ψ : State n, ‖ψ‖ = 1 → ∃ Φ : State (μ + n), IsSplit U V p ψ Φ

/-- **BCCKS (9)**: `U|Ψ⟩ = √(1 − p) |0^μ⟩V|ψ⟩ − √p |Φ⟩`, the equation that defines `|Ψ^⊥⟩`. -/
def IsComplement (U : Op (μ + n)) (V : Op n) (p : ℝ) (ψ : State n) (Φ Ψ : State (μ + n)) : Prop :=
  act U Ψ =
    ((Real.sqrt (1 - p) : ℝ) : ℂ) • tensor (ket 0) (act V ψ) - ((Real.sqrt p : ℝ) : ℂ) • Φ

/-- **BCCKS (12)**: `Q := (⟨0^μ| ⊗ 𝟙)U†ΠU(|0^μ⟩ ⊗ 𝟙)`, an operator on `n` qubits. -/
def qOp (U : Op (μ + n)) : Op n :=
  (zeroIn μ n)ᴴ * Uᴴ * zeroProj μ n * U * zeroIn μ n

/-- **BCCKS Lemma 3.7.** Under the hypotheses, for every state `ψ` and every `Φ` as in (8): there is
exactly one `Ψ` solving (9), and it is a state, orthogonal to `|0^μ⟩|ψ⟩`, with `Π|Ψ⟩ = 0`. -/
def SubspaceLemma : Prop :=
  ∀ (μ n : ℕ) (U : Op (μ + n)) (V : Op n) (p : ℝ), Setup U V p →
    ∀ (ψ : State n) (Φ : State (μ + n)), ‖ψ‖ = 1 → IsSplit U V p ψ Φ →
      (∃! Ψ : State (μ + n), IsComplement U V p ψ Φ Ψ) ∧
      ∀ Ψ : State (μ + n), IsComplement U V p ψ Φ Ψ →
        ‖Ψ‖ = 1 ∧ ⟪tensor (ket 0) ψ, Ψ⟫_ℂ = 0 ∧ act (zeroProj μ n) Ψ = 0

/-- **The operator `Q` in the proof of BCCKS Lemma 3.7, and the block `oaa2d`'s last sentence.**
Under the hypotheses:
1. (13): for every state `ψ`, `‖ΠU|0^μ⟩|ψ⟩‖² = p` and `⟨ψ|Q|ψ⟩ = p`;
2. the source's `Q = p𝟙`, on `n` qubits;
3. the block's `ΠU†ΠUΠ = pΠ`, on `μ + n` qubits. -/
def QIdentity : Prop :=
  ∀ (μ n : ℕ) (U : Op (μ + n)) (V : Op n) (p : ℝ), Setup U V p →
    (∀ ψ : State n, ‖ψ‖ = 1 →
      ‖act (zeroProj μ n) (act U (tensor (ket 0) ψ))‖ ^ 2 = p ∧
        ⟪ψ, act (qOp U) ψ⟫_ℂ = (p : ℂ)) ∧
    qOp U = (p : ℂ) • (1 : Op n) ∧
    zeroProj μ n * Uᴴ * zeroProj μ n * U * zeroProj μ n = (p : ℂ) • zeroProj μ n

/-- The statement of item `OAA2D`. -/
def Statement : Prop :=
  SubspaceLemma ∧ QIdentity

end

end QCertBench.OAA2D
