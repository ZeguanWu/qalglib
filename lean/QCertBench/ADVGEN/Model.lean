import QCertBench.ADVPOS.Model

/-!
# ADVGEN: the adversary matrices, the two adversary bounds and the progress function (definitions)

Item `ADVGEN` (`items/ADVGEN/ITEM.md`), library block `advgen`, the second target of family `ADV`.
This file only defines; it states and proves nothing. `QCertBench.ADVGEN.Statement` states the item's
claims about these definitions.

## Source

P. Høyer, T. Lee, R. Špalek, *Negative weights make adversaries stronger*, arXiv:quant-ph/0611054v2
(library source `HLS07`), checked against rendered PDF pages on 2026-11-01:

* §1.1, p. 3: "Let `f : S → Σ_O` be a function, with `S ⊆ Σ_Iⁿ` the set of inputs. We assume
  `Σ_I = {0, 1, …, |Σ_I| − 1}`". "Let `Γ` be a Hermitian matrix with rows and columns labeled by
  elements of `S`. We say that `Γ` is an adversary matrix for `f` if `Γ[x, y] = 0` whenever
  `f(x) = f(y)`."
* §1.1, p. 3, Definitions 1 and 2: `ADV(f) = max_{Γ ≥ 0, Γ ≠ 0} ‖Γ‖ / max_i ‖Γ ∘ D_i‖`, over
  "nonnegative symmetric adversary matrices", and `ADV^±(f) = max_{Γ ≠ 0} ‖Γ‖ / max_i ‖Γ ∘ D_i‖`.
  "`D_i` is a zero-one matrix where `D_i[x, y] = 1` if `x_i ≠ y_i` and `D_i[x, y] = 0` otherwise."
* §2.2, p. 6: the query `O|x⟩|i, p⟩ = e^{(2πi/|Σ_I|) p x_i}|x⟩|i, p⟩`, extended by the identity on the
  workspace; the alternative `|x⟩|i, p⟩ ↦ |x⟩|i, (x_i + p) mod |Σ_I|⟩`, "equivalent, as can be seen by
  conjugating with the quantum Fourier transform on `|p⟩`".
* §3, p. 7: `|Ψ^t⟩ = ∑_x δ_x|x⟩|ψ_x^t⟩`, `ρ^{(t)} = Tr_I|Ψ^t⟩⟨Ψ^t|`, and `W^t = ⟨Γ, ρ^{(t)}⟩`.

## Model (each point is a reading choice listed in `ITEM.md`)

* **The algorithm** is `ADVPOS`'s `Algorithm`, and bounded error is `ADVPOS`'s `ComputesOn`, both
  reused unchanged. The labels of the accessible memory are `P × Fin q × Z`: the query register
  `|i, p⟩` and the workspace, with `q = |Σ_I|`.
* **Queries.** `ADVPOS.Model` has `xorQuery` for any additive alphabet, which is the source's
  alternative query for `Fin q` (addition in `Fin q` is modulo `q`), and `phaseQuery` only for bits.
  This source's own query is the phase query for any `q`, so this file adds `rootPhaseQuery`. For
  `q = 2` it is `ADVPOS.phaseQuery` (`Sanity.lean`). This is the one extension of `ADVPOS`'s model; the
  frozen files of `ADVPOS` are not edited.
* **Inputs.** `S` is a finite set of input strings, and `f` and `Γ` live on `S` only (`↥S`), as printed:
  `Γ` has "rows and columns labeled by elements of `S`". The total case is `S = Finset.univ`.
* **Norms.** `‖Γ‖` is the spectral norm, Mathlib's `L2Operator` norm on matrices
  (`Matrix.Norms.L2Operator`), and `Γ ⊙ D_i` is Mathlib's Hadamard product.
* **The maxima.** `maskedMax` is `max_i ‖Γ ∘ D_i‖`, as an `iSup` over the finite set of positions
  (`0` if there are no positions). `advPM` and `advPos` are `sSup`s of the printed ratios over `Γ ≠ 0`.
  In Lean `sSup ∅ = 0`, so a constant `f`, which has no admissible `Γ ≠ 0` and no printed value, has
  value `0`. The claim `AdvIsMax` shows that otherwise `advPM` is a maximum, as printed, and that the
  denominator is positive.
* **The progress function.** `reducedInput` is the source's `ρ^{(t)} = Tr_I|Ψ^t⟩⟨Ψ^t|`, entry by entry,
  and `progress` is its `W^t = ⟨Γ, ρ^{(t)}⟩`, with `HELSTROM.hsInner` as the inner product. The source
  notes that `W^t` is real; `progress` is the real part, and `Sanity.lean` shows that the imaginary part
  is `0`. The source also writes `ρ^{(t)} = Gram(δ_x|ψ_x^t⟩ : x ∈ S)`, which for complex `δ` is the
  transpose of this matrix (`ITEM.md`, issue ADVGEN-1). `ADVPOS`'s `rho` and `progress` are not used:
  their amplitudes are real and their measure sums absolute values over a relation.
-/

namespace QCertBench.ADVGEN

open Matrix Finset QCertBench.HELSTROM QCertBench.ADVPOS
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

/-! ## The phase query for any input alphabet -/

section Queries

variable {P : Type*} (Z : Type*) [DecidableEq P] [DecidableEq Z] {q : ℕ}

/-- **`HLS07` §2.2, p. 6**: the query `O|x⟩|i, p⟩ = e^{(2πi/|Σ_I|) p x_i}|x⟩|i, p⟩`, with the identity on
the workspace `Z`, for the input alphabet `Σ_I = Fin q`. -/
def rootPhaseQuery (x : P → Fin q) : Matrix (P × Fin q × Z) (P × Fin q × Z) ℂ :=
  Matrix.diagonal fun w =>
    Complex.exp (2 * Real.pi * Complex.I / q * ((w.2.1 : ℕ) * (x w.1 : ℕ)))

end Queries

/-! ## Adversary matrices and the two adversary bounds -/

section Adversary

variable {P L α : Type*} [Fintype P] [DecidableEq L]

/-- **`HLS07` Definition 1**: "`D_i[x, y] = 1` if `x_i ≠ y_i` and `D_i[x, y] = 0` otherwise", on the
input set `S`. -/
def diffMask (S : Finset (P → L)) (i : P) : Matrix S S ℂ :=
  Matrix.of fun x y => if x.1 i ≠ y.1 i then 1 else 0

/-- **`HLS07` §1.1, p. 3**: `Γ` is an adversary matrix for `f : S → Σ_O`: it is Hermitian, its rows and
columns are labeled by `S`, and `Γ[x, y] = 0` whenever `f(x) = f(y)`. -/
def IsAdversaryMatrix {S : Finset (P → L)} (f : S → α) (Γ : Matrix S S ℂ) : Prop :=
  Γ.IsHermitian ∧ ∀ x y, f x = f y → Γ x y = 0

/-- The nonnegative adversary matrices of **`HLS07` Definition 1**: real entries that are nonnegative.
Being Hermitian and real, such a matrix is the source's "nonnegative symmetric" matrix. -/
def IsNonnegative {S : Finset (P → L)} (Γ : Matrix S S ℂ) : Prop :=
  ∀ x y, ∃ r : ℝ, 0 ≤ r ∧ Γ x y = r

/-- The denominator of **`HLS07` Definitions 1 and 2**: `max_i ‖Γ ∘ D_i‖`. -/
def maskedMax {S : Finset (P → L)} (Γ : Matrix S S ℂ) : ℝ :=
  ⨆ i : P, ‖Γ ⊙ diffMask S i‖

/-- The printed ratio of **`HLS07` Definitions 1 and 2**: `‖Γ‖ / max_i ‖Γ ∘ D_i‖`. -/
def advRatio {S : Finset (P → L)} (Γ : Matrix S S ℂ) : ℝ :=
  ‖Γ‖ / maskedMax Γ

/-- The ratios that **`HLS07` Definition 2** maximizes: all adversary matrices `Γ ≠ 0`. -/
def advPMRatios {S : Finset (P → L)} (f : S → α) : Set ℝ :=
  {r | ∃ Γ : Matrix S S ℂ, IsAdversaryMatrix f Γ ∧ Γ ≠ 0 ∧ r = advRatio Γ}

/-- The ratios that **`HLS07` Definition 1** maximizes: nonnegative adversary matrices `Γ ≠ 0`. -/
def advPosRatios {S : Finset (P → L)} (f : S → α) : Set ℝ :=
  {r | ∃ Γ : Matrix S S ℂ, IsAdversaryMatrix f Γ ∧ IsNonnegative Γ ∧ Γ ≠ 0 ∧ r = advRatio Γ}

/-- **`HLS07` Definition 2**: `ADV^±(f) = max_{Γ ≠ 0} ‖Γ‖ / max_i ‖Γ ∘ D_i‖`. The claim `AdvIsMax` shows
that the supremum is a maximum when `f` is not constant. -/
def advPM {S : Finset (P → L)} (f : S → α) : ℝ :=
  sSup (advPMRatios f)

/-- **`HLS07` Definition 1**: `ADV(f) = max_{Γ ≥ 0, Γ ≠ 0} ‖Γ‖ / max_i ‖Γ ∘ D_i‖`. -/
def advPos {S : Finset (P → L)} (f : S → α) : ℝ :=
  sSup (advPosRatios f)

end Adversary

/-! ## The progress function (`HLS07` §3) -/

section Progress

variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

/-- **`HLS07` §3, p. 7**: `ρ^{(t)} = Tr_I|Ψ^t⟩⟨Ψ^t|` for `|Ψ^t⟩ = ∑_x δ_x|x⟩|ψ_x^t⟩`, "the reduced density
matrix of the state `|Ψ^t⟩` on the input register": the entry at `(x, y)` is
`δ_x δ_y^* ⟨ψ_y^t|ψ_x^t⟩`, the form printed on p. 9. -/
def reducedInput (A : Algorithm W) (Q : I → Matrix W W ℂ) (δ : I → ℂ) (t : ℕ) : Matrix I I ℂ :=
  Matrix.of fun x y =>
    δ x * star (δ y) * ⟪A.stateAfter (Q y) t, A.stateAfter (Q x) t⟫_ℂ

/-- **`HLS07` §3, p. 7**: the progress function `W^t = ⟨Γ, ρ^{(t)}⟩`, where `⟨A, B⟩ = Tr(A^* B)` (§2.1,
p. 5). "Note that `W^t` is real, as both `Γ` and `ρ^{(t)}` are Hermitian"; this is its real part. -/
def progress (A : Algorithm W) (Q : I → Matrix W W ℂ) (Γ : Matrix I I ℂ) (δ : I → ℂ) (t : ℕ) : ℝ :=
  (hsInner Γ (reducedInput A Q δ t)).re

end Progress

/-- The constant of **`HLS07` Theorem 2** for any output alphabet: `(1 - 2√(ε(1 - ε)) - 2ε) / 2`. For
Boolean output the theorem's constant is `(1 - 2√(ε(1 - ε))) / 2`, which is `ADVPOS.advConstant ε`. -/
def advGenConstant (ε : ℝ) : ℝ :=
  (1 - 2 * √(ε * (1 - ε)) - 2 * ε) / 2

end

end QCertBench.ADVGEN
