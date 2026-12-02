import QCertBench.DENSITY.Model

/-!
# TRACEDIST: the trace norm and the trace distance (definitions)

Item `TRACEDIST` (`items/TRACEDIST/ITEM.md`), library block `tracedist`. This file only defines;
it states and proves nothing. `QCertBench.TRACEDIST.Statement` states the item's claims about
these definitions. Later items (Holevo–Helstrom, Fuchs–van de Graaf, the gentle measurement
lemma, the quantum union bound, the diamond norm, tomography, …) build on this file, so both
definitions below are part of the frozen statement.

## Sources

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, author's
  PDF (library source `TQI`), §1.1.3, p. 34:
  * (1.181) "`‖A‖₁ = Tr(√(A*A))`, which is equal to the sum of the singular values of `A`. For
    two density operators `ρ, σ ∈ D(X)`, the value `‖ρ − σ‖₁` is typically referred to as the
    trace distance between `ρ` and `σ`." Here `A ∈ L(X, Y)` is any operator, square or not.
* M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, 10th Anniversary
  Edition, Cambridge University Press, 2010 (library source `NC`), §9.2.1, p. 403:
  * (9.11) "`D(ρ, σ) ≡ ½ tr|ρ − σ|`, where as per usual we define `|A| ≡ √(A†A)` to be the
    positive square root of `A†A`."

Formulas checked against rendered PDF pages on 2026-10-28 (TQI printed p. 34; NC p. 403).

## Model (each point is a reading choice listed in `ITEM.md`)

* **The trace norm** (`traceNorm`) is TQI's (1.181) and NC's `tr|A|`: the trace of the positive
  square root of `A*A`, for a complex matrix `A` with any finite row and column index types
  (TQI's `L(X, Y)` with `X = ℂ^n`, `Y = ℂ^m`). The square root is Mathlib's continuous functional
  calculus `cfc Real.sqrt` applied to the Hermitian matrix `A*A`: with `A*A = U diag(μ) U*`, it is
  `U diag(√μ) U*` (`Matrix.IsHermitian.cfc_eq`). The trace of that matrix is real; the definition
  takes its real part, so `traceNorm A : ℝ`.
* **The trace distance** (`traceDist`) is the block's and NC's `D(ρ, σ) = ½‖ρ − σ‖₁`, on square
  complex matrices over any finite index (on CIRCUIT's `n`-qubit register, `Op n`). TQI calls
  `‖ρ − σ‖₁` itself the trace distance; this item follows the block and NC (factor `½`). It is
  defined for all square matrices; the claims are about density operators (DENSITY's
  `IsDensity`) and pure states (DENSITY's `ketbra`).
-/

namespace QCertBench.TRACEDIST

open Matrix

noncomputable section

/-- **The trace norm** (TQI (1.181); NC (9.11)): `‖A‖₁ = Tr √(A*A)`, the trace of the positive
square root of `A*A`, taken by the continuous functional calculus of the Hermitian matrix `A*A`.
The trace is real (claim `TraceNorm`); this is its real part. -/
def traceNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) : ℝ :=
  (trace (cfc Real.sqrt (Aᴴ * A))).re

/-- **The trace distance** (NC (9.11); the block): `D(ρ, σ) = ½‖ρ − σ‖₁`. -/
def traceDist {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  traceNorm (ρ - σ) / 2

end

end QCertBench.TRACEDIST
