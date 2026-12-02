import QCertBench.DFT.Defs

/-!
# CONV: cyclic shifts, phase operators and cyclic convolution (definitions)

Item `CONV` (`items/CONV/ITEM.md`), library block `conv`. This file only defines; it states and
proves nothing. `QCertBench.CONV.Statement` states the item's claims about these definitions and
DFT's `dft`. Both files are part of the frozen statement.

## Sources

* C. Lomont, *The hidden subgroup problem – review and open problems*, arXiv:quant-ph/0411037v1
  (library source `Lom`), §3.5.2, Eqs. (57)–(59) (p. 20): for a finite abelian group `G`,
  `F_G = (1/√|G|) ∑_{g,h ∈ G} χ_g(h) |g⟩⟨h|`, the translation operator `τ_t = ∑_{g ∈ G} |t + g⟩⟨g|`
  and the phase-change operator `φ_h = ∑_{g ∈ G} χ_g(h) |g⟩⟨g|`; "for cyclic `G = ℤ_N` … `χ_h(g) =
  e^{2πihg/N}`", so `F_{ℤ_N}` is DFT's `dft N` and `χ_g(h) = ω_N^{gh}`.
* R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (library source `dW`), §4.3
  (p. 31) and Chapter 4, Exercise 2 (p. 35): the convolution `(a ∗ b)_ℓ = (1/√N) ∑_{j=0}^{N-1} a_j
  b_{ℓ-j mod N}`.

## Conventions (each is a reading choice listed in `ITEM.md`)

* **Labels** are DFT's `Fin N`, with Lean's addition and subtraction modulo `N` on `Fin N`, so
  `t + j` is `(t + j) mod N` and `l - j` is `(l - j) mod N`.
* **Direction of the shift**: `shift N t` maps `|j⟩` to `|j + t⟩` (Lomont (58)), so on vectors
  `(shift N t *ᵥ v) i = v (i - t)`.
* **Circulant matrices** are Mathlib's `Matrix.circulant c`, the matrix with entries
  `c (i - j)` (first column `c`); it is not redefined here.
* **Two convolutions.** `cconv` is the cyclic convolution without a factor, the one for which the
  block's "factor `√N`" appears; `dwConv` is de Wolf's, with the factor `1/√N` inside. They differ
  only by that factor.
-/

namespace QCertBench.CONV

open QCertBench.DFT

noncomputable section

/-- **Lomont (58)**, `G = ℤ_N`: the translation (cyclic shift) operator `τ_t = ∑_g |t + g⟩⟨g|`.
Its entry `(i, j)` is `1` if `i = t + j` and `0` otherwise, so it maps `|j⟩` to `|j + t⟩`. -/
def shift (N : ℕ) (t : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if i = t + j then 1 else 0

/-- **Lomont (59)**, `G = ℤ_N`: the phase-change operator `φ_h = ∑_g χ_g(h) |g⟩⟨g|` with
`χ_g(h) = ω_N^{gh}`, the diagonal matrix `diag(ω_N^{gh})_g`. -/
def phase (N : ℕ) (h : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun g => root N ^ ((g : ℕ) * (h : ℕ))

/-- The cyclic convolution without a factor, `(a ⊛ b)_ℓ = ∑_{j=0}^{N-1} a_j b_{(ℓ-j) mod N}`. -/
def cconv (N : ℕ) (a b : Fin N → ℂ) : Fin N → ℂ :=
  fun l => ∑ j : Fin N, a j * b (l - j)

/-- **de Wolf §4.3; Ch. 4, Ex. 2**: the convolution `(a ∗ b)_ℓ = (1/√N) ∑_{j=0}^{N-1} a_j
b_{ℓ-j mod N}`. -/
def dwConv (N : ℕ) (a b : Fin N → ℂ) : Fin N → ℂ :=
  fun l => ((Real.sqrt N : ℝ) : ℂ)⁻¹ * ∑ j : Fin N, a j * b (l - j)

end

end QCertBench.CONV
