import Mathlib

/-!
# DILATION: the Hermitian dilation of a matrix (definition, frozen)

Item `DILATION` (`items/DILATION/ITEM.md`), library block `dilation`. This file only defines; the
item claims no theorem (scope option A, decided by the coordinating session on 2026-11-14): every
claim the source makes about the dilation is asserted there without proof and is recorded as an
issue under rule 5 (DILATION-1 to DILATION-8). Later items that use the dilation (`hhl`,
`pinvstate`, block-encoding and QSVT items) import this file, and may claim properties of it where
their own sources prove them.

## Source

A. W. Harrow, A. Hassidim, S. Lloyd, *Quantum algorithm for linear systems of equations*,
arXiv:0811.3171v3 (SHA-256 `a15b70b8123984a650cc3f3df2476edb7d381c29d8406297ba3d048ae5915c24`):
* p. 2, Eq. (1): "If `A` is not Hermitian, define `C = (0 A; A† 0)`";
* App. A, §4, p. 11, (A33): for `A ∈ ℂ^{M×N}`, "Define `H = (0 A; A† 0)`".

## Representation (a reading choice listed in `ITEM.md`)

* `A` is a complex matrix with rows indexed by `m` and columns by `n`, any index types (`Fin M` and
  `Fin N` for HHL's `ℂ^{M×N}`).
* The dilation is indexed by `m ⊕ n`: the first block of rows and columns is `m` (HHL's `|0⟩`
  half, `ℂ^M`), the second `n` (the `|1⟩` half, `ℂ^N`). It is Mathlib's block matrix
  `Matrix.fromBlocks 0 A A.conjTranspose 0`, with `A.conjTranspose` (`Aᴴ`) the conjugate
  transpose `A†`.
-/

namespace QCertBench.DILATION

/-- **The Hermitian dilation** `(0 A; A† 0)` of a complex `m × n` matrix `A` (HHL arXiv:0811.3171v3,
Eq. (1), p. 2, and (A33), p. 11): the `(m ⊕ n) × (m ⊕ n)` block matrix with zero diagonal blocks,
`A` in the upper right block and the conjugate transpose `A†` in the lower left block. -/
def dilation {m n : Type*} (A : Matrix m n ℂ) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  Matrix.fromBlocks 0 A A.conjTranspose 0

end QCertBench.DILATION
