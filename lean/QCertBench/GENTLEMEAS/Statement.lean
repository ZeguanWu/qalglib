import QCertBench.GENTLEMEAS.Defs

/-!
# GENTLEMEAS: the statement

The claims of item `GENTLEMEAS` about Winter's fidelity (`QCertBench.GENTLEMEAS.Defs`), item TRACEDIST's
trace norm and distance, and item DENSITY's states. Source: A. Winter, arXiv:1409.2536v1 (`Win99`),
§V, pp. 2483–2484: Lemmas 7, 8 and 9 with their proofs.

* `FidelityConvention`: Winter's `F(ρ, σ) = Tr(ρσ)` for pure `ρ` is the square of item FIDELITY's root
  fidelity (issue GML-1).
* `Lemma7` (pure states): `1 − F(ρ, σ) = D(ρ, σ)²` for pure `ρ`, `σ`.
* `Lemma8` (mixed state): `D ≥ 1 − F ≥ D²` for pure `ρ` and a state `σ`.
* `Lemma8Sub`: the remark after Lemma 8, "the inequalities of this lemma still hold if only
  `∑_j q_j ≤ 1`", for the second inequality and a rank-one `σ = |φ⟩⟨φ|` with `‖φ‖ ≤ 1`. This is the
  case the proof of Lemma 9 uses. The first inequality fails for `∑_j q_j < 1` (issue GM-2).
* `Lemma9` (gentle measurement): for a state `ρ` and `0 ≤ X ≤ 1` with `1 − Tr(ρX) ≤ λ ≤ 1`,
  `‖ρ − √X ρ √X‖₁ ≤ √(8λ)`.

## Modeling choices (reading choices in `ITEM.md`)

* States on `ℂ^ι`, any finite `ι` (Winter's Hilbert space is finite-dimensional in his setting);
  states are item DENSITY's `IsDensity`; pure states are `ketbra u` for unit vectors `u`.
* `D` is item TRACEDIST's `traceDist` (`½‖·‖₁`) and `‖·‖₁` its `traceNorm`; `F` is `winterF`.
* "`X` a positive operator with `X ≤ 1`" is `X ⪰ 0` and `1 − X ⪰ 0` (Mathlib's `PosSemidef`);
  `√X` is the positive square root `cfc Real.sqrt X`, as in item FIDELITY; `Tr(ρX)` is the real part
  of the trace.

Auto-approved 2026-11-10 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.GENTLEMEAS

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST QCertBench.FIDELITY
open scoped ComplexOrder

/-- **Winter's `F` against the root fidelity** (issue GML-1): for a pure `ρ = |u⟩⟨u|` and a state `σ`,
`F(ρ, σ) = Tr(ρσ)` is the square of item FIDELITY's `F(ρ, σ) = ‖√ρ√σ‖₁`. -/
def FidelityConvention : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (u : EuclideanSpace ℂ ι) (σ : Matrix ι ι ℂ),
    ‖u‖ = 1 → IsDensity σ → winterF (ketbra u) σ = fidelity (ketbra u) σ ^ 2

/-- **`Win99` Lemma 7 (Pure state)**, p. 2483: "Let `ρ = |ψ⟩⟨ψ|` and `σ = |φ⟩⟨φ|` pure states. Then
`1 − F(ρ, σ) = D(ρ, σ)²`." -/
def Lemma7 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (u v : EuclideanSpace ℂ ι), ‖u‖ = 1 → ‖v‖ = 1 →
    1 - winterF (ketbra u) (ketbra v) = traceDist (ketbra u) (ketbra v) ^ 2

/-- **`Win99` Lemma 8 (Mixed state)**, p. 2483: "Let `σ` an arbitrary mixed state (and `ρ` pure as
above). Then `D ≥ 1 − F ≥ D²`." -/
def Lemma8 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (u : EuclideanSpace ℂ ι) (σ : Matrix ι ι ℂ),
    ‖u‖ = 1 → IsDensity σ →
    1 - winterF (ketbra u) σ ≤ traceDist (ketbra u) σ ∧
      traceDist (ketbra u) σ ^ 2 ≤ 1 - winterF (ketbra u) σ

/-- **The remark after Lemma 8**, p. 2484 ("Observe that the inequalities of this lemma still hold if
only `∑_j q_j ≤ 1`"), for the second inequality and a rank-one `σ = |φ⟩⟨φ|` with `Tr σ = ‖φ‖² ≤ 1`:
`D² ≤ 1 − F`. The proof of Lemma 9 uses it with `σ = √X π_k √X`. -/
def Lemma8Sub : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (u φ : EuclideanSpace ℂ ι), ‖u‖ = 1 → ‖φ‖ ≤ 1 →
    traceDist (ketbra u) (ketbra φ) ^ 2 ≤ 1 - winterF (ketbra u) (ketbra φ)

/-- **`Win99` Lemma 9 (Gentle measurement)**, p. 2484: "Let `ρ` be a state, and `X` a positive
operator with `X ≤ 1` and `1 − Tr(ρX) ≤ λ ≤ 1`. Then `‖ρ − √X ρ √X‖₁ ≤ √(8λ)`." -/
def Lemma9 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ X : Matrix ι ι ℂ) (lam : ℝ),
    IsDensity ρ → X.PosSemidef → (1 - X).PosSemidef →
    1 - (trace (ρ * X)).re ≤ lam → lam ≤ 1 →
    traceNorm (ρ - cfc Real.sqrt X * ρ * cfc Real.sqrt X) ≤ Real.sqrt (8 * lam)

/-- The statement of item `GENTLEMEAS`. -/
def Statement : Prop :=
  FidelityConvention ∧ Lemma7 ∧ Lemma8 ∧ Lemma8Sub ∧ Lemma9

end QCertBench.GENTLEMEAS
