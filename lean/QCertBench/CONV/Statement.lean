import QCertBench.CONV.Defs

/-!
# CONV: shift and circulant diagonalization, the convolution theorem (statement)

Item `CONV` (`items/CONV/ITEM.md`), library block `conv`: "`F_N` diagonalizes every cyclic shift
and every circulant matrix. The transform of a cyclic convolution is the pointwise product of the
transforms, with the factor `√N` fixed by the unitary normalization." The definitions are DFT's
`root` and `dft` (frozen, item DFT), `QCertBench.CONV.Defs` (frozen with this file) and Mathlib's
`Matrix.circulant`. This file states; it proves nothing. `QCertBench.CONV.Main` proves
`statement : Statement` and `derived : Derived`.

## Which source proves what (re-read on rendered pages, 2026-11-06; see `ITEM.md`, R1)

* **Shifts: proved.** C. Lomont, arXiv:quant-ph/0411037v1 (`Lom`), §3.5.2, Theorem 3.12, Eq. (69)
  (p. 21), `F_G τ_t = φ_t F_G` for every finite abelian `G` and every `t ∈ G`, with a printed proof.
  Lomont is the source of the library edge `abhsp` → `conv`. `Statement` is its cyclic case
  `G = ℤ_N` (`ShiftLaw`) and the same identity read as a diagonalization (`ShiftDiagonal`, local
  steps from (69) and DFT's unitarity). This is the item's one complete source theorem.
* **Circulant matrices: no source.** Neither de Wolf (arXiv:1907.09415v6, `dW`) §4.3, nor
  Nielsen–Chuang (10th anniversary edition, `NC`) App. A2.3, nor Lomont states it; it is the block's
  own sentence (issue CONV-2).
* **Convolution: stated, not proved.** dW §4.3 (p. 31) says "It is easy to show (Exercise 2)", and
  Ch. 4, Ex. 2 (p. 35) has no proof, hint or solution; NC App. A2.3 does not state it (CONV-1).

Under AGENTS.md rule 5 and the auto-approval defaults, the last two are not in `Statement`. They are
recorded in `Derived`, with the agent's derivation from (69) by linearity, and are not counted as
source theorems. Counting them needs no Lean change, only the records (R1, option (b)).

## Not stated

* Lomont (67) `χ_h(t) τ_t φ_h = φ_h τ_t` and (68) `F_G φ_h = τ_{-h} F_G`: "The rest are similar",
  no proof (CONV-3). They are not in the block; `Sanity.lean` checks them.
* Theorem 3.12 for a general finite abelian `G` (left to `abhsp`), and dW §4.3's polynomial
  product `c_ℓ = √N (a ∗ b)_ℓ` and FFT cost (not in the block).
-/

namespace QCertBench.CONV

open Matrix QCertBench.DFT

noncomputable section

/-- **Lomont Theorem 3.12, Eq. (69)**, for `G = ℤ_N`: `F_N τ_t = φ_t F_N` for every `t`. -/
def ShiftLaw : Prop :=
  ∀ (N : ℕ) (t : Fin N), dft N * shift N t = phase N t * dft N

/-- **Block `conv`, shifts**: `F_N` diagonalizes every cyclic shift. `F_N τ_t F_N^† = φ_t`, which
is diagonal, and `τ_t = F_N^† φ_t F_N`. Equivalently, the vector `F_N^†|g⟩` is an eigenvector of
`τ_t` with eigenvalue `ω_N^{gt}`, and the Fourier basis state `F_N|g⟩` is an eigenvector of `τ_t`
with eigenvalue `ω_N^{-gt}`. -/
def ShiftDiagonal : Prop :=
  ∀ (N : ℕ) (t : Fin N),
    dft N * shift N t * (dft N)ᴴ = phase N t ∧
    shift N t = (dft N)ᴴ * phase N t * dft N ∧
    (∀ g : Fin N,
      shift N t *ᵥ ((dft N)ᴴ *ᵥ Pi.single g 1) =
        root N ^ ((g : ℕ) * (t : ℕ)) • ((dft N)ᴴ *ᵥ Pi.single g 1)) ∧
    (∀ g : Fin N,
      shift N t *ᵥ (dft N *ᵥ Pi.single g 1) =
        root N ^ (-(((g : ℕ) : ℤ) * ((t : ℕ) : ℤ))) • (dft N *ᵥ Pi.single g 1))

/-- The statement of item `CONV`: Lomont (69) for `ℤ_N`, read as the diagonalization of every
cyclic shift. -/
def Statement : Prop :=
  ShiftLaw ∧ ShiftDiagonal

/-- **Block `conv`, circulant matrices** (no source; issue CONV-2): for every circulant matrix
`C = circulant c` (entries `c (i - j)`), `F_N C F_N^† = diag(√N (F_N c)_g)_g`, so `F_N`
diagonalizes `C` and its eigenvalues are `√N (F_N c)_g = ∑_t c_t ω_N^{gt}`. -/
def CirculantDiagonal : Prop :=
  ∀ (N : ℕ) (c : Fin N → ℂ),
    dft N * circulant c * (dft N)ᴴ =
      diagonal fun g => ((Real.sqrt N : ℝ) : ℂ) * (dft N *ᵥ c) g

/-- **dW §4.3; Ch. 4, Ex. 2, the printed claim** (no proof; issue CONV-1): with `â = F_N a` and
de Wolf's convolution, `(a ∗ b)^_ℓ = â_ℓ · b̂_ℓ` for every `ℓ`. dW has `a, b ∈ ℝ^N`; here they are
complex (R6). -/
def Exercise2 : Prop :=
  ∀ (N : ℕ) (a b : Fin N → ℂ) (l : Fin N),
    (dft N *ᵥ dwConv N a b) l = (dft N *ᵥ a) l * (dft N *ᵥ b) l

/-- **Block `conv`, convolution** (issue CONV-1): for the cyclic convolution without a factor,
`F_N (a ⊛ b) = √N (F_N a) ⊙ (F_N b)`, the factor `√N` coming from the unitary normalization. -/
def ConvolutionSqrtN : Prop :=
  ∀ (N : ℕ) (a b : Fin N → ℂ) (l : Fin N),
    (dft N *ᵥ cconv N a b) l = ((Real.sqrt N : ℝ) : ℂ) * ((dft N *ᵥ a) l * (dft N *ᵥ b) l)

/-- The block's other sentences, recorded and proved as the agent's derivation from (69); not
counted as source theorems (R1, CONV-1, CONV-2). -/
def Derived : Prop :=
  CirculantDiagonal ∧ Exercise2 ∧ ConvolutionSqrtN

end

end QCertBench.CONV
