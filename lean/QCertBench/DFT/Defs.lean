import Mathlib

/-!
# DFT: the discrete Fourier transform (definitions)

Item `DFT` (`items/DFT/ITEM.md`), library block `dft`. This file only defines; it states and
proves nothing. `QCertBench.DFT.Statement` states the item's claims about these definitions.
Later items (QFT, item 6, first) build on this file, so both definitions are part of the frozen
statement.

## Source

* R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (library source `dW`), §4.1
  (p. 29): "Let `ω_N = e^{2πi/N}` be an `N`-th primitive root of unity … The rows of the matrix
  will be indexed by `j ∈ {0, …, N-1}` and the columns by `k ∈ {0, …, N-1}`. Define the
  `(j, k)`-entry of the matrix `F_N` by `(1/√N) ω_N^{jk}`, where the exponent `jk` is the usual
  product of two integers."
* The same matrix in D. Dervovic et al., arXiv:1802.08227v1 (`DHM`) §2.2.1 (`D_{jk} = ω^{jk}/√N`,
  `ω = e^{i2π/N}`); D. Coppersmith, arXiv:quant-ph/0201067v1 (`Cop`) p. 2 (`N = 2^L`); A. Barenco
  et al., arXiv:quant-ph/9601018v1 (`BEST`) Eqs. (1)–(2) (`N = s`).

## Conventions (each is a reading choice listed in `ITEM.md`)

* **Sign and scaling** (library issue QI1): the exponent is `+2πi jk/N` and the factor is `1/√N`,
  as in all four sources above. Mathlib's `ZMod.dft` has the opposite sign and no normalization;
  it is not used here (`Sanity.lean` relates the two).
* **Indices** are `Fin N`: label `j` is the integer `(j : ℕ) ∈ {0, …, N-1}`. The exponent is the
  natural-number product `(j : ℕ) * (k : ℕ)`, not reduced mod `N`.
* **`1/√N`** is the inverse of the real square root, cast to `ℂ`, the same form as CIRCUIT's
  `hadamardMat`.
* **Every `N`.** The source has `N ≥ 1`. For `N = 0` the matrix is empty and `root 0 = 1` (Lean's
  `x / 0 = 0`); no claim depends on that value.
-/

namespace QCertBench.DFT

noncomputable section

/-- `ω_N = e^{2πi/N}` (de Wolf §4.1). -/
def root (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / N)

/-- The discrete Fourier transform `F_N = (1/√N) (ω_N^{jk})_{j,k=0}^{N-1}` (de Wolf §4.1),
indexed by `Fin N`. -/
def dft (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => ((Real.sqrt N : ℝ) : ℂ)⁻¹ * root N ^ ((j : ℕ) * (k : ℕ))

end

end QCertBench.DFT
