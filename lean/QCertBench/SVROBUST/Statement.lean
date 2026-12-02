import QCertBench.QSVT.Statement

/-!
# SVROBUST: robustness of polynomial singular value transformation (statement)

Item `SVROBUST` (`items/SVROBUST/ITEM.md`), library block `svrobust`. This file states; it proves
nothing. `QCertBench.SVROBUST.Main` states `statement : Statement`, which step 3 proves.

## Source

A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond: exponential
improvements for quantum matrix arithmetics*, arXiv:1806.01838v1 (library source `GSLW`, registry key
`arxiv:1806.01838`), §3.3, pp. 23–24. Formulas checked against rendered PDF pages on 2026-11-06.

* **Lemma 22** (Robustness of singular value transformation 2, p. 23). "If `P ∈ ℂ[x]` is a degree-`n`
  polynomial satisfying the requirements of Corollary 8, moreover `A, Ã ∈ ℂ^{d̃×d}` are matrices of
  operator norm at most 1, then we have that `‖P^{(SV)}(A) − P^{(SV)}(Ã)‖ ≤ 4n√‖A − Ã‖`."
* **Its proof** (pp. 23–24). `ε = ‖Ã − A‖`; `B = [[A, 0], [0, 0]]`, `B̃ = [[(Ã − A)/ε, 0], [0, 0]]` in
  `ℂ^{(d+d̃)×(d+d̃)}`; a unitary `U ∈ ℂ^{4(d+d̃)×4(d+d̃)}` with `U = [[B, 0, ·, ·], [0, B̃, ·, ·], …]`,
  which "must exist because `‖B‖ ≤ 1` and `‖B̃‖ ≤ 1`"; `Π`, `Π̃` the projectors onto the first `d`,
  `d̃` coordinates, so `Π̃UΠ = A`; `W = [[√(1/(1+ε)) I, −√(ε/(1+ε)) I, 0, 0],
  [√(ε/(1+ε)) I, √(1/(1+ε)) I, 0, 0], [0, 0, I, 0], [0, 0, 0, I]]`; `Ū := W†UW` with
  `Π̃ŪΠ = Ã/(1+ε)`; `‖W − I‖ = √(2 − 2/√(1+ε)) ≤ √ε`, so `‖U − Ū‖ ≤ 2√ε`; with `Π' = Π̃` for odd `n`,
  `Π' = Π` for even `n`, `Φ` as in Corollary 8, Theorem 17 gives
  `‖P^{(SV)}(A) − P^{(SV)}(Ã/(1+ε))‖ = ‖Π'U_ΦΠ − Π'Ū_ΦΠ‖ ≤ ‖U_Φ − Ū_Φ‖ ≤ n‖U − Ū‖ ≤ 2n√‖A − Ã‖`;
  the same with `B' = [[Ã, 0], [0, 0]]` and `U' = [[B', 0, ·, ·], [0, 0, ·, ·], …]` gives
  `‖P^{(SV)}(Ã) − P^{(SV)}(Ã/(1+ε))‖ ≤ 2n√‖A − Ã‖`; "We can conclude using the triangle inequality."
* **Footnote 11** (p. 23), a check of tightness for `d = d̃ = 1` with `T_d`: a remark, not part of the
  lemma, and not stated.

## Reading (each point is a reading choice in `ITEM.md`)

* **The matrices.** `A, Ã ∈ ℂ^{d̃×d}` are read as item `QSVT` reads Definition 16's `A` (its reading 7):
  maps `img Π → img Π̃` on a finite-dimensional complex inner product space `E`, for orthogonal
  projectors `Π`, `Π̃` with `rank Π = d`, `rank Π̃ = d̃`, written in the orthonormal bases of a singular
  value decomposition. `IsSVD Π Π̃ A …` says `A = ∑ ς_i|ψ̃_i⟩⟨ψ_i|` with `ψ`, `ψ̃` orthonormal bases of
  `img Π`, `img Π̃`, so `A` vanishes on `ker Π` and takes values in `img Π̃`. `A` and `Ã` have the same
  shape: the same `Π`, `Π̃`. The source's matrices are the case `E = ℂ^m`, `m ≥ max(d, d̃)`, with `Π`,
  `Π̃` the projectors onto the first `d`, `d̃` coordinates; in orthonormal bases the operator norm on `E`
  is the matrix operator norm.
* **`P^{(SV)}`** is `QSVT.svOdd (polyFun P)` for odd `n` and `QSVT.svEven (polyFun P)` for even `n`
  (Definition 16), not redefined; `P` has the parity of `n` by the requirements of Corollary 8.
* **Every decomposition.** The claim holds for every singular value decomposition of `A` and every one
  of `Ã`, chosen independently (`QSVT`'s reading 3). One exists (`QSVT.exists_svd`).
* **"Degree-`n` … satisfying the requirements of Corollary 8"** is `QSPREAL.Requirements n P`: exact
  degree `n` and `QSPCHAR.CondP n P`. The form with `deg P ≤ n` is a lemma outside the statement.
* **`n = 0` is included.** The requirements make `P` a constant of modulus `1`, and both sides of the
  claim are `0`. The proof's appeal to Corollary 8 fails at `n = 0` (Corollary 8 is false there,
  issue QSPR-2), so this case is a local derivation.
* **`ε = 0` is included.** The printed `B̃ = (Ã − A)/ε` is undefined there; the claim then says that
  two decompositions of the same operator give the same `P^{(SV)}`.
* **The norm** is Mathlib's operator norm on `E →L[ℂ] E` (block `opnorm`), in the hypotheses and in
  the conclusion; `√` is `Real.sqrt`.

Auto-approved 2026-11-06 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.SVROBUST

open Polynomial QCertBench.QSVT
open QCertBench.QSPREAL (Requirements)

noncomputable section

universe u

/-- **GSLW Lemma 22** on one space `E`. For every `n`, every `P` of degree `n` satisfying the
requirements of Corollary 8, all orthogonal projectors `Π`, `Π̃`, all `A`, `Ã` of operator norm at
most `1`, every singular value decomposition of `A` and every one of `Ã` between `img Π` and
`img Π̃`: `‖P^{(SV)}(A) − P^{(SV)}(Ã)‖ ≤ 4n√‖A − Ã‖`, with `P^{(SV)}` the odd form of Definition 16 for
odd `n` and the even form for even `n`. -/
def Lemma22 (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    Prop :=
  ∀ (n : ℕ) (P : ℂ[X]), Requirements n P →
  ∀ (Pi Pit A At : E →L[ℂ] E), IsStarProjection Pi → IsStarProjection Pit → ‖A‖ ≤ 1 → ‖At‖ ≤ 1 →
  ∀ (d dt : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E), IsSVD Pi Pit A d dt ς ψ ψt →
  ∀ (d' dt' : ℕ) (ς' : ℕ → ℝ) (ψ' ψt' : ℕ → E), IsSVD Pi Pit At d' dt' ς' ψ' ψt' →
    (Odd n → ‖svOdd (polyFun P) d dt ς ψ ψt - svOdd (polyFun P) d' dt' ς' ψ' ψt'‖ ≤
      4 * (n : ℝ) * √‖A - At‖) ∧
    (Even n → ‖svEven (polyFun P) d ς ψ - svEven (polyFun P) d' ς' ψ'‖ ≤
      4 * (n : ℝ) * √‖A - At‖)

/-- The statement of item `SVROBUST`: GSLW Lemma 22 on every finite-dimensional complex inner product
space. -/
def Statement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E], Lemma22 E

end

end QCertBench.SVROBUST
