import QCertBench.OAA2D.Statement

/-!
# OAA: oblivious amplitude amplification (statement)

Item `OAA` (`items/OAA/ITEM.md`), library block `oaa`, the target of the OAA family. This file
defines and states; it proves nothing. `QCertBench.OAA.Main` states `statement : Statement`, which
step 3 proves.

## Source

D. W. Berry, A. M. Childs, R. Cleve, R. Kothari, R. D. Somma, *Exponential improvement in precision
for simulating sparse Hamiltonians*, arXiv:1312.1414v2 (library source `BCCKS`, registry key
`arxiv:1312.1414`), §3, PDF pp. 9–11, checked against rendered pages on 2026-10-31.

**Lemma 3.6 (Oblivious amplitude amplification).** "Let `U` and `V` be unitary matrices on `μ + n`
qubits and `n` qubits, respectively, and let `θ ∈ (0, π/2)`. Suppose that for any `n`-qubit state
`|ψ⟩`,

  `U|0^μ⟩|ψ⟩ = sin(θ)|0^μ⟩V|ψ⟩ + cos(θ)|Φ^⊥⟩`,   (6)

where `|Φ^⊥⟩` is an `(μ + n)`-qubit state that depends on `|ψ⟩` and satisfies `Π|Φ^⊥⟩ = 0`, where
`Π := |0^μ⟩⟨0^μ| ⊗ 𝟙`. Let `R := 2Π − 𝟙` and `S := −URU†R`. Then for any `ℓ ∈ ℤ`,

  `S^ℓ U|0^μ⟩|ψ⟩ = sin((2ℓ + 1)θ)|0^μ⟩V|ψ⟩ + cos((2ℓ + 1)θ)|Φ^⊥⟩`."   (7)

The proof (PDF pp. 10–11) writes `|Ψ⟩ := |0^μ⟩|ψ⟩` and `|Φ⟩ := |0^μ⟩V|ψ⟩`, and defines `|Ψ^⊥⟩` by

  `U|Ψ^⊥⟩ := cos(θ)|Φ⟩ − sin(θ)|Φ^⊥⟩`   (17)

with `Π|Ψ^⊥⟩ = 0` by Lemma 3.7, then

  `U†|Φ⟩ = sin(θ)|Ψ⟩ + cos(θ)|Ψ^⊥⟩`   (18)
  `U†|Φ^⊥⟩ = cos(θ)|Ψ⟩ − sin(θ)|Ψ^⊥⟩`   (19)
  `S|Φ⟩ = cos(2θ)|Φ⟩ − sin(2θ)|Φ^⊥⟩`   (20)
  `S|Φ^⊥⟩ = sin(2θ)|Φ⟩ + cos(2θ)|Φ^⊥⟩`   (21)

"Thus we see that `S` acts as a rotation by `2θ` in the subspace `span{|Φ⟩, |Φ^⊥⟩}`, and the result
follows."

The library block calls the ancilla count `ℓ` and the iteration count `k`; the source's are `μ` and
`ℓ`, which are used here, as in item `OAA2D`.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers, `Π`, "state"** are those of item `OAA2D`: CIRCUIT's registers, ancilla on the first
  `μ` wires, BLOCKENC's `zeroProj μ n`, unit vectors.
* **`θ`** is chosen before `ψ`, so it is the same for every state (issue OAA-1). `Φ^⊥` is chosen
  after `ψ`. Both endpoints `θ = 0` and `θ = π/2` are outside, as printed.
* **`R` and `S`** are functions of `μ`, `n` and `U` only. They take no `ψ`, `V` or `θ`, which is the
  block's point: "the input state need not be known or reflected about".
* **`S^ℓ` for `ℓ ∈ ℤ`** is Mathlib's integer power of a matrix (`Matrix` `DivInvMonoid`); `S` is
  unitary, so `S^{-1} = S†` is the true inverse (shown in `QCertBench.OAA.Sanity`).
* **No program, query or gate count:** Lemma 3.6 states none.

Later items (`roaa`, the LCU, Taylor, Dyson and MPF families) use `Setup`, `IsSplit`, `reflR` and
`iterS` with `QCertBench.OAA.Main`; `QCertBench.OAA.Bridge` translates to item `OAA2D`'s `√p` form.
-/

namespace QCertBench.OAA

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped InnerProductSpace

noncomputable section

variable {μ n : ℕ}

/-- **BCCKS (6) with `Π|Φ^⊥⟩ = 0`**, for one state `ψ`: `Φ` is a state with `Π|Φ⟩ = 0` and
`U|0^μ⟩|ψ⟩ = sin(θ)|0^μ⟩V|ψ⟩ + cos(θ)|Φ⟩`. -/
def IsSplit (U : Op (μ + n)) (V : Op n) (θ : ℝ) (ψ : State n) (Φ : State (μ + n)) : Prop :=
  ‖Φ‖ = 1 ∧ act (zeroProj μ n) Φ = 0 ∧
    act U (tensor (ket 0) ψ) =
      ((Real.sin θ : ℝ) : ℂ) • tensor (ket 0) (act V ψ) + ((Real.cos θ : ℝ) : ℂ) • Φ

/-- **The hypotheses of BCCKS Lemma 3.6**: `U` and `V` are unitary, `θ ∈ (0, π/2)`, and for any state
`ψ` there is a state `Φ` as in (6). `θ` does not depend on `ψ`; `Φ` does. -/
def Setup (U : Op (μ + n)) (V : Op n) (θ : ℝ) : Prop :=
  U ∈ unitaryGroup (Qubits (μ + n)) ℂ ∧ V ∈ unitaryGroup (Qubits n) ℂ ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
    ∀ ψ : State n, ‖ψ‖ = 1 → ∃ Φ : State (μ + n), IsSplit U V θ ψ Φ

/-- `R := 2Π − 𝟙`. It depends only on the register sizes. -/
def reflR (μ n : ℕ) : Op (μ + n) :=
  (2 : ℂ) • zeroProj μ n - 1

/-- `S := −URU†R`. It depends only on `U`. -/
def iterS (U : Op (μ + n)) : Op (μ + n) :=
  -(U * reflR μ n * Uᴴ * reflR μ n)

/-- **BCCKS Lemma 3.6.** Under the hypotheses, for every state `ψ`, every `Φ` as in (6) and every
integer `ℓ`: Eq. (7). -/
def Lemma36 : Prop :=
  ∀ (μ n : ℕ) (U : Op (μ + n)) (V : Op n) (θ : ℝ), Setup U V θ →
    ∀ (ψ : State n) (Φ : State (μ + n)), ‖ψ‖ = 1 → IsSplit U V θ ψ Φ →
      ∀ ℓ : ℤ, act (iterS U ^ ℓ) (act U (tensor (ket 0) ψ)) =
        ((Real.sin ((2 * ℓ + 1) * θ) : ℝ) : ℂ) • tensor (ket 0) (act V ψ) +
          ((Real.cos ((2 * ℓ + 1) * θ) : ℝ) : ℂ) • Φ

/-- **Eqs. (17)–(19) of the proof of Lemma 3.6.** Under the hypotheses, for every state `ψ` and every
`Φ` as in (6): (17) has exactly one solution `Ψ`, and it is a state with `Π|Ψ⟩ = 0`, orthogonal to
`|0^μ⟩|ψ⟩`, that satisfies (18) and (19). -/
def Eqs17to19 : Prop :=
  ∀ (μ n : ℕ) (U : Op (μ + n)) (V : Op n) (θ : ℝ), Setup U V θ →
    ∀ (ψ : State n) (Φ : State (μ + n)), ‖ψ‖ = 1 → IsSplit U V θ ψ Φ →
      (∃! Ψ : State (μ + n), act U Ψ =
        ((Real.cos θ : ℝ) : ℂ) • tensor (ket 0) (act V ψ) - ((Real.sin θ : ℝ) : ℂ) • Φ) ∧
      ∀ Ψ : State (μ + n), act U Ψ =
          ((Real.cos θ : ℝ) : ℂ) • tensor (ket 0) (act V ψ) - ((Real.sin θ : ℝ) : ℂ) • Φ →
        ‖Ψ‖ = 1 ∧ act (zeroProj μ n) Ψ = 0 ∧ ⟪tensor (ket 0) ψ, Ψ⟫_ℂ = 0 ∧
        act Uᴴ (tensor (ket 0) (act V ψ)) =
          ((Real.sin θ : ℝ) : ℂ) • tensor (ket 0) ψ + ((Real.cos θ : ℝ) : ℂ) • Ψ ∧
        act Uᴴ Φ =
          ((Real.cos θ : ℝ) : ℂ) • tensor (ket 0) ψ - ((Real.sin θ : ℝ) : ℂ) • Ψ

/-- **Eqs. (20)–(21) and "`S` acts as a rotation by `2θ`".** Under the hypotheses, for every state
`ψ` and every `Φ` as in (6): (20), (21), and the vector at angle `φ` from `|Φ^⊥⟩` in
`span{|0^μ⟩V|ψ⟩, |Φ^⊥⟩}` goes to angle `φ + 2θ`. -/
def Eqs20to21 : Prop :=
  ∀ (μ n : ℕ) (U : Op (μ + n)) (V : Op n) (θ : ℝ), Setup U V θ →
    ∀ (ψ : State n) (Φ : State (μ + n)), ‖ψ‖ = 1 → IsSplit U V θ ψ Φ →
      act (iterS U) (tensor (ket 0) (act V ψ)) =
          ((Real.cos (2 * θ) : ℝ) : ℂ) • tensor (ket 0) (act V ψ) -
            ((Real.sin (2 * θ) : ℝ) : ℂ) • Φ ∧
      act (iterS U) Φ =
          ((Real.sin (2 * θ) : ℝ) : ℂ) • tensor (ket 0) (act V ψ) +
            ((Real.cos (2 * θ) : ℝ) : ℂ) • Φ ∧
      ∀ φ : ℝ, act (iterS U)
          (((Real.sin φ : ℝ) : ℂ) • tensor (ket 0) (act V ψ) + ((Real.cos φ : ℝ) : ℂ) • Φ) =
        ((Real.sin (φ + 2 * θ) : ℝ) : ℂ) • tensor (ket 0) (act V ψ) +
          ((Real.cos (φ + 2 * θ) : ℝ) : ℂ) • Φ

/-- The statement of item `OAA`. -/
def Statement : Prop :=
  Lemma36 ∧ Eqs17to19 ∧ Eqs20to21

end

end QCertBench.OAA
