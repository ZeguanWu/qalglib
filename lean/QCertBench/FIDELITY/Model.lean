import QCertBench.TRACEDIST.Model

/-!
# FIDELITY: the fidelity function (definition)

Item `FIDELITY` (`items/FIDELITY/ITEM.md`), library block `fidelity`. This file only defines; it
states and proves nothing. `QCertBench.FIDELITY.Statement` states the item's claims about this
definition. Later items (Uhlmann's theorem, Fuchs–van de Graaf, the gentle measurement lemma,
direct fidelity estimation, …) build on this file, so the definition below is part of the frozen
statement.

## Sources

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, author's
  PDF (library source `TQI`), §3.2, p. 139:
  * Definition 3.11: "Let `P, Q ∈ Pos(X)` be positive semidefinite operators, for `X` a complex
    Euclidean space. The fidelity `F(P, Q)` between `P` and `Q` is defined as (3.64)
    `F(P, Q) = ‖√P √Q‖₁`."
  * (3.65): `F(P, Q) = Tr(√(√Q P √Q))`.
* M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, 10th Anniversary
  Edition, Cambridge University Press, 2010 (library source `NC`), §9.2.2, p. 409:
  * (9.53): "`F(ρ, σ) ≡ tr √(ρ^{1/2} σ ρ^{1/2})`", the block's formula.

Formulas checked against rendered PDF pages on 2026-11-01 (TQI printed pp. 139–142; NC pp. 409–410).

## Model (each point is a reading choice listed in `ITEM.md`)

* **The root fidelity.** `F`, not `F²`: the block's "root fidelity of Nielsen–Chuang and Watrous".
* **The definition** (`fidelity`) is TQI's (3.64), on TRACEDIST's `traceNorm`, so that later
  items compare it with the trace distance directly. The claim `Forms` proves it equal to the
  block's and NC's formula (9.53) and to TQI's (3.65) on positive semidefinite operators.
* **The square root** is the one TRACEDIST uses (its reading choice R4): Mathlib's continuous
  functional calculus `cfc Real.sqrt` of the Hermitian matrix, `U diag(√μ) U*` for
  `P = U diag(μ) U*`. It is written out, with no new name. `Sanity.lean` shows that on a positive
  semidefinite `P` it is positive semidefinite, squares to `P` and is Mathlib's `CFC.sqrt P`.
* **The domain.** The formula is total on square complex matrices over any finite index (on
  CIRCUIT's `n`-qubit register, `Op n`). TQI's domain is `Pos(X)`, and the claims assume positive
  semidefinite operators or density operators (DENSITY's `IsDensity`). Outside that domain the
  value means nothing, and no claim is made about it.
-/

namespace QCertBench.FIDELITY

open Matrix QCertBench.TRACEDIST

noncomputable section

/-- **The fidelity** (TQI Definition 3.11, (3.64)): `F(P, Q) = ‖√P √Q‖₁`, the trace norm of the
product of the positive square roots. It is the root fidelity: `F`, not `F²`. -/
def fidelity {ι : Type*} [Fintype ι] [DecidableEq ι] (P Q : Matrix ι ι ℂ) : ℝ :=
  traceNorm (cfc Real.sqrt P * cfc Real.sqrt Q)

end

end QCertBench.FIDELITY
