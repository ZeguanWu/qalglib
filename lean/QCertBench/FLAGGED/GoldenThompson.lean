import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Complex.Order

/-!
# The Golden–Thompson inequality — flagged: proof not found yet

**Flag: proof not found yet** (owner decision 2026-11-12, `items/FLAGGED_RESULTS.md`).

The Golden–Thompson inequality: for Hermitian matrices `A`, `B` of the same (finite) size,
`Tr e^{A+B} ≤ Tr(e^A e^B)`.

* Sources: S. Golden, *Lower bounds for the Helmholtz function*, Phys. Rev. 137 (1965) B1127;
  C. J. Thompson, *Inequality with applications in statistical mechanics*, J. Math. Phys. 6
  (1965) 1812.
* Used by: S. Kale's PhD thesis (Princeton TR-804-07, 2007), Lemma 2 (cited there, not proved);
  Arora–Kale (J. ACM 63(2):12, 2016); Arora–Hazan–Kale (Theory of Computing 8, 2012);
  Brandão–Svore (arXiv:1609.05537); van Apeldoorn–Gilyén–Gribling–de Wolf (arXiv:1705.01843).

No proof of it is readable in the project's sources, and neither Mathlib v4.35.0 nor the library
has one. By the owner's decision it is taken as true with the flag above, **never as an axiom**:
this module only defines the proposition `GoldenThompson` and proves nothing. Every theorem that
uses it takes it as an explicit hypothesis `(hGT : GoldenThompson)`.

Reading: the matrices are complex, indexed by any finite type; Hermitian means `Aᴴ = A`; `e^X` is
the matrix exponential (`NormedSpace.exp`); `Tr` is the trace; `≤` is the order of `ℂ`
(`ComplexOrder`: equal imaginary parts and `≤` on the real parts). Both traces are real for
Hermitian `A` and `B`, so this is the published inequality of real numbers.
-/

namespace QCertBench.FLAGGED

open Matrix
open scoped ComplexOrder

universe u

/-- **The Golden–Thompson inequality** (Golden 1965; Thompson 1965): for Hermitian matrices `A`,
`B` of the same size, `Tr e^{A+B} ≤ Tr(e^A e^B)`.

**Flag: proof not found yet** (owner decision 2026-11-12, `items/FLAGGED_RESULTS.md`). This is a
proposition, not an axiom: theorems that use it take it as an explicit hypothesis. -/
def GoldenThompson : Prop :=
  ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ),
    A.IsHermitian → B.IsHermitian →
      (NormedSpace.exp (A + B)).trace ≤ (NormedSpace.exp A * NormedSpace.exp B).trace

end QCertBench.FLAGGED
