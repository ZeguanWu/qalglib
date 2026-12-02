import QCertBench.FIDELITY.Model
import QCertBench.DENSITY.Model

/-!
# FVDG: the Fuchs–van de Graaf inequalities (statement)

Item `FVDG` (`items/FVDG/ITEM.md`), library block `fvdg`, a target of the family `DIST`.
This file states; it proves nothing and defines no new object. `QCertBench.FVDG.Main` states
`statement : Statement`, which step 3 proves.

## The block and the sources

The block: "`1 − F(ρ,σ) ≤ D(ρ,σ) ≤ √(1 − F(ρ,σ)²)`, with equality on the right for pure states."

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, author's PDF
  (library source `TQI`), §3.2.3, printed pp. 161–163, **Theorem 3.33** (Fuchs–van de Graaf
  inequalities): "Let `X` be a complex Euclidean space and let `ρ, σ ∈ D(X)` be density operators.
  It holds that (3.204) `1 − ½‖ρ − σ‖₁ ≤ F(ρ, σ) ≤ √(1 − ¼‖ρ − σ‖₁²)`. Equivalently,
  (3.205) `2 − 2F(ρ, σ) ≤ ‖ρ − σ‖₁ ≤ 2√(1 − F(ρ, σ)²)`." Proved on p. 162, with an alternative
  proof of the first inequality on p. 163 (Lemma 3.34, (3.219)).
* M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, 10th Anniversary
  Edition, Cambridge University Press, 2010 (library source `NC`), §9.2.3, pp. 415–416:
  (9.97)–(9.99) `D(|a⟩, |b⟩) = √(1 − F(|a⟩, |b⟩)²)` for pure states, and
  (9.110) `1 − F(ρ, σ) ≤ D(ρ, σ) ≤ √(1 − F(ρ, σ)²)`.

Formulas checked against rendered PDF pages (TQI printed pp. 161–163 and p. 34; NC pp. 415–416)
on 2026-11-09.

## What is stated

* `TraceNormForm`: TQI Theorem 3.33 as printed, both (3.204) and (3.205), with TQI's
  `‖ρ − σ‖₁` (TRACEDIST's `traceNorm`, no factor `½`).
* `Block`: the block's form and NC (9.110), with the trace distance `D = ½‖ρ − σ‖₁`
  (TRACEDIST's `traceDist`). It is (3.205) divided by `2`.
* `PureStates`: the block's "with equality on the right for pure states", NC (9.97)–(9.99): for
  unit vectors `u`, `v`, `D(uu*, vv*) = √(1 − F(uu*, vv*)²)`.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Trace distance.** TRACEDIST's `traceDist ρ σ = ½‖ρ − σ‖₁` (frozen), the block's and NC's
  `D`. TQI calls `‖ρ − σ‖₁` itself the trace distance (issue TD-1); TQI's printed form is stated
  with `traceNorm (ρ - σ)`, so no conversion is hidden.
* **Fidelity.** FIDELITY's `fidelity` (frozen): the root fidelity `F(P, Q) = ‖√P √Q‖₁` of TQI
  (3.64), equal to NC's (9.53) by FIDELITY's claim `Forms`. It is `F`, not `F²` (issue FID-1).
* **Domain.** Density operators (DENSITY's `IsDensity`: positive semidefinite, trace `1`) on
  `ℂ^ι` for every finite index `ι`, TQI's `D(X)` for any complex Euclidean space `X` and NC's
  states. Not only qubit registers: the proof moves to a qubit register for Uhlmann's theorem.
* **Pure states.** Both states pure: `ρ = uu*`, `σ = vv*` for unit vectors `u`, `v` (DENSITY's
  `ketbra`), as in NC (9.97). If only one state is pure, the right inequality can be strict.
* **Square roots.** Mathlib's `Real.sqrt` (`√`). For density operators its arguments
  `1 − F²` and `1 − ¼‖ρ − σ‖₁²` are nonnegative (`0 ≤ F ≤ 1` by FIDELITY; `‖ρ − σ‖₁ ≤ 2` by the
  second inequality itself), so the convention `√x = 0` for `x < 0` plays no role.
-/

namespace QCertBench.FVDG

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST QCertBench.FIDELITY
open scoped InnerProductSpace ComplexOrder

/-- **TQI Theorem 3.33** as printed, for density operators `ρ`, `σ` on `ℂ^ι`, any finite `ι`:
* (3.204): `1 − ½‖ρ − σ‖₁ ≤ F(ρ, σ) ≤ √(1 − ¼‖ρ − σ‖₁²)`;
* (3.205): `2 − 2F(ρ, σ) ≤ ‖ρ − σ‖₁ ≤ 2√(1 − F(ρ, σ)²)`.
Here `‖·‖₁` is TRACEDIST's `traceNorm` and `F` is FIDELITY's root fidelity. -/
def TraceNormForm : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ), IsDensity ρ → IsDensity σ →
    (1 - traceNorm (ρ - σ) / 2 ≤ fidelity ρ σ ∧
      fidelity ρ σ ≤ √(1 - traceNorm (ρ - σ) ^ 2 / 4)) ∧
    (2 - 2 * fidelity ρ σ ≤ traceNorm (ρ - σ) ∧
      traceNorm (ρ - σ) ≤ 2 * √(1 - fidelity ρ σ ^ 2))

/-- **The block's form and NC (9.110)**: for density operators `ρ`, `σ` on `ℂ^ι`, any finite `ι`,
`1 − F(ρ, σ) ≤ D(ρ, σ) ≤ √(1 − F(ρ, σ)²)`, with TRACEDIST's `D = ½‖ρ − σ‖₁`. -/
def Block : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ), IsDensity ρ → IsDensity σ →
    1 - fidelity ρ σ ≤ traceDist ρ σ ∧ traceDist ρ σ ≤ √(1 - fidelity ρ σ ^ 2)

/-- **Equality on the right for pure states** (the block; NC (9.97)–(9.99)): for unit vectors
`u`, `v` in `ℂ^ι`, any finite `ι`, `D(uu*, vv*) = √(1 − F(uu*, vv*)²)`. -/
def PureStates : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (u v : EuclideanSpace ℂ ι), ‖u‖ = 1 → ‖v‖ = 1 →
    traceDist (ketbra u) (ketbra v) = √(1 - fidelity (ketbra u) (ketbra v) ^ 2)

/-- The statement of item `FVDG`: the Fuchs–van de Graaf inequalities in TQI's printed form
(trace norm) and in the block's and NC's form (trace distance), with the block's equality for
pure states. -/
def Statement : Prop :=
  TraceNormForm ∧ Block ∧ PureStates

end QCertBench.FVDG
