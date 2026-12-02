import QCertBench.WALKCHEB.Model

/-!
# WALKCHEB: Childs' quantum walk and its powers (statement)

Item `WALKCHEB` (`items/WALKCHEB/ITEM.md`), library block `walkcheb`. The definitions are in
`QCertBench.WALKCHEB.Model`, whose header records the model and quotes the source. This file
states; it proves nothing. `QCertBench.WALKCHEB.Main` proves `statement : Statement` and
`negativeDiagonal : NegativeDiagonal`.

## What is stated (CKS = Childs–Kothari–Somma, arXiv:1511.02306v2, §4.1, pp. 16–18)

* `NormBound`, p. 17: "since `‖A‖_max ≤ 1` and `A` is `d`-sparse, we have that `‖H‖ ≤ 1`" (spectral
  norm, `d`-sparse by HAMSIM's `IsRowSparse`).
* `Observe`, proof of Lemma 15: "Observe that `T†T = 𝟙` and `T†ST = H`."
* `Lemma15`, Lemma 15: for an eigenvector `|λ⟩` of `H` with `λ ∈ (−1, 1)`, `T|λ⟩` and `|⊥_λ⟩` of
  Eq. (58) are orthonormal, span `span{T|λ⟩, ST|λ⟩}`, and `W` maps them to the columns of
  `[[λ, −√(1 − λ²)], [√(1 − λ²), λ]]`; for `|λ| = 1`, `WT|λ⟩ = λT|λ⟩`.
* `Lemma16`, Lemma 16: for `λ ∈ [−1, 1]` and every positive integer `n`, the `n`-th power of that
  matrix is `[[𝒯_n(λ), −√(1 − λ²) 𝒰_{n−1}(λ)], [√(1 − λ²) 𝒰_{n−1}(λ), 𝒯_n(λ)]]`.
* `Eq71`, Eq. (71) and the sentence after it: `WⁿT|λ⟩ = 𝒯_n(λ)T|λ⟩ + √(1 − λ²)𝒰_{n−1}(λ)|⊥_λ⟩` for
  every eigenvector, with `𝒯_n(λ) = λⁿ` and `|⊥_λ⟩ = 0` when `|λ| = 1`.
* `Eq72`, Eq. (72): `WⁿT|ψ⟩ = T𝒯_n(H)|ψ⟩ + |⊥_ψ⟩` with `|⊥_ψ⟩` orthogonal to every `T|j⟩`.
* `BlockForm`, the library block's "hence `T†WⁿT = T_n(H)`", the matrix form of Eq. (72).

`n` is a positive integer throughout, as in Lemma 16; `n = 0` is checked in `Sanity` only.

Not stated (reasons in `ITEM.md`): that `W` and `T` "can be implemented using `O(1)` queries to
`𝒫_A`" and gate-efficiently, and that (73) "can be performed using `O(n)` queries" (cited to BC12
and BCK15, R9); the unitary implementation of `T` and Eq. (73) (R9).

## Issue WALKCHEB-1 (`NegativeDiagonal`, not part of `Statement`)

A consistent choice of square roots exists only when every diagonal entry of `A` is a nonnegative
real: on the diagonal, CKS's condition says `|√(A*_{jj})|² = A*_{jj}`. Without it the claims fail:
for the `1 × 1` Hamiltonian `A = (−1/2)` with `d = 1`, which meets every other assumption of §4.1,
every choice of square root gives `T†ST = (1/2) ≠ H`, and `⟨T|λ⟩, WT|λ⟩⟩ = 1/2 ≠ λ = −1/2` for its
eigenvector, against Lemma 15's top-left entry.
-/

namespace QCertBench.WALKCHEB

open Matrix
open QCertBench.QUBITIZATION (mv rotBlock)
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

/-- **CKS p. 17, before Lemma 15**: "since `‖A‖_max ≤ 1` and `A` is `d`-sparse, we have that
`‖H‖ ≤ 1`", for every `d`-sparse Hamiltonian `A` with `‖A‖_max ≤ 1`, `H = A/d`, in the spectral
norm. -/
def NormBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) (A : Matrix ι ι ℂ),
    0 < d → A.IsHermitian → (∀ j k, ‖A j k‖ ≤ 1) → Sparse.IsRowSparse d A → ‖hamH d A‖ ≤ 1

/-- **CKS, proof of Lemma 15**: "Observe that `T†T = 𝟙` and `T†ST = H`." -/
def Observe : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) (A : Matrix ι ι ℂ) (ν : ι → Fin d → ι)
    (r : ι → ι → ℂ), IsInput d A ν r →
    (isoT d A ν r)ᴴ * isoT d A ν r = 1 ∧ (isoT d A ν r)ᴴ * swapOp ι * isoT d A ν r = hamH d A

/-- **CKS Lemma 15**, with Eq. (58) of its proof. Let `|λ⟩ = x` be a unit eigenvector of `H = A/d`
with eigenvalue `λ = l`. If `λ ∈ (−1, 1)`: the vectors `T|λ⟩` and `|⊥_λ⟩` are orthonormal, satisfy
(58) `ST|λ⟩ = λT|λ⟩ + √(1 − λ²)|⊥_λ⟩`, span the subspace `span{T|λ⟩, ST|λ⟩}`, and `W` maps them to
the columns of `[[λ, −√(1 − λ²)], [√(1 − λ²), λ]]` (`rotBlock λ`), the first row and column being
`T|λ⟩`. If `|λ| = 1`: `WT|λ⟩ = λT|λ⟩`. -/
def Lemma15 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) (A : Matrix ι ι ℂ) (ν : ι → Fin d → ι)
    (r : ι → ι → ℂ), IsInput d A ν r →
    ∀ (l : ℝ) (x : EuclideanSpace ℂ ι), ‖x‖ = 1 → mv (hamH d A) x = (l : ℂ) • x →
      (|l| < 1 →
        ‖mv (isoT d A ν r) x‖ = 1 ∧ ‖perpVec d A ν r l x‖ = 1 ∧
        ⟪mv (isoT d A ν r) x, perpVec d A ν r l x⟫_ℂ = 0 ∧
        mv (swapOp ι) (mv (isoT d A ν r) x) =
          (l : ℂ) • mv (isoT d A ν r) x +
            ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) • perpVec d A ν r l x ∧
        Submodule.span ℂ {mv (isoT d A ν r) x, perpVec d A ν r l x} =
          Submodule.span ℂ {mv (isoT d A ν r) x, mv (swapOp ι) (mv (isoT d A ν r) x)} ∧
        mv (walkOp d A ν r) (mv (isoT d A ν r) x) =
          rotBlock l 0 0 • mv (isoT d A ν r) x + rotBlock l 1 0 • perpVec d A ν r l x ∧
        mv (walkOp d A ν r) (perpVec d A ν r l x) =
          rotBlock l 0 1 • mv (isoT d A ν r) x + rotBlock l 1 1 • perpVec d A ν r l x) ∧
      (|l| = 1 → mv (walkOp d A ν r) (mv (isoT d A ν r) x) = (l : ℂ) • mv (isoT d A ν r) x)

/-- **CKS Lemma 16.** For `λ ∈ [−1, 1]` and every positive integer `n`,
`[[λ, −√(1 − λ²)], [√(1 − λ²), λ]]ⁿ =
[[𝒯_n(λ), −√(1 − λ²) 𝒰_{n−1}(λ)], [√(1 − λ²) 𝒰_{n−1}(λ), 𝒯_n(λ)]]`. -/
def Lemma16 : Prop :=
  ∀ l : ℝ, -1 ≤ l → l ≤ 1 → ∀ n : ℕ, 0 < n → rotBlock l ^ n = powBlock l n

/-- **CKS Eq. (71) and the sentence after it.** For a unit eigenvector `|λ⟩ = x` of `H` with
eigenvalue `λ = l` and every positive integer `n`:
`WⁿT|λ⟩ = 𝒯_n(λ)T|λ⟩ + √(1 − λ²)𝒰_{n−1}(λ)|⊥_λ⟩`; and when `|λ| = 1`, `|⊥_λ⟩ = 0`,
`𝒯_n(λ) = λⁿ` and `WⁿT|λ⟩ = λⁿT|λ⟩`. -/
def Eq71 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) (A : Matrix ι ι ℂ) (ν : ι → Fin d → ι)
    (r : ι → ι → ℂ), IsInput d A ν r →
    ∀ (l : ℝ) (x : EuclideanSpace ℂ ι), ‖x‖ = 1 → mv (hamH d A) x = (l : ℂ) • x →
      ∀ n : ℕ, 0 < n →
        mv (walkOp d A ν r ^ n) (mv (isoT d A ν r) x) =
            powBlock l n 0 0 • mv (isoT d A ν r) x + powBlock l n 1 0 • perpVec d A ν r l x ∧
          (|l| = 1 →
            perpVec d A ν r l x = 0 ∧
              (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval (l : ℂ) = (l : ℂ) ^ n ∧
              mv (walkOp d A ν r ^ n) (mv (isoT d A ν r) x) = (l : ℂ) ^ n • mv (isoT d A ν r) x)

/-- **CKS Eq. (72).** For every positive integer `n` and every `|ψ⟩ ∈ ℂ^N`,
`WⁿT|ψ⟩ = T𝒯_n(H)|ψ⟩ + |⊥_ψ⟩`, where `|⊥_ψ⟩` is orthogonal to `T|j⟩` for every `j ∈ [N]`. -/
def Eq72 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) (A : Matrix ι ι ℂ) (ν : ι → Fin d → ι)
    (r : ι → ι → ℂ), IsInput d A ν r →
    ∀ n : ℕ, 0 < n → ∀ ψ : EuclideanSpace ℂ ι, ∃ φ : WalkSpace ι,
      mv (walkOp d A ν r ^ n) (mv (isoT d A ν r) ψ) =
          mv (isoT d A ν r) (mv (Polynomial.aeval (hamH d A) (Polynomial.Chebyshev.T ℂ (n : ℤ))) ψ) +
            φ ∧
        ∀ j : ι, ⟪mv (isoT d A ν r) (EuclideanSpace.single j 1), φ⟫_ℂ = 0

/-- **The library block's "hence `T†WⁿT = T_n(H)`"**, the matrix form of Eq. (72), for every
positive integer `n`. -/
def BlockForm : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) (A : Matrix ι ι ℂ) (ν : ι → Fin d → ι)
    (r : ι → ι → ℂ), IsInput d A ν r →
    ∀ n : ℕ, 0 < n →
      (isoT d A ν r)ᴴ * walkOp d A ν r ^ n * isoT d A ν r =
        Polynomial.aeval (hamH d A) (Polynomial.Chebyshev.T ℂ (n : ℤ))

/-- The statement of item `WALKCHEB`: CKS §4.1, the bound `‖H‖ ≤ 1`, the observations
`T†T = 𝟙` and `T†ST = H`, Lemmas 15 and 16, Eqs. (71) and (72), and the block's matrix form. -/
def Statement : Prop :=
  NormBound ∧ Observe ∧ Lemma15 ∧ Lemma16 ∧ Eq71 ∧ Eq72 ∧ BlockForm

/-! ## Issue WALKCHEB-1: negative diagonal entries -/

/-- The `1 × 1` Hamiltonian `A = (−1/2)`. -/
noncomputable def negA : Matrix (Fin 1) (Fin 1) ℂ :=
  !![-(1 / 2 : ℂ)]

/-- The oracle's only position for `negA`, `d = 1`. -/
def negNu : Fin 1 → Fin 1 → Fin 1 :=
  fun _ _ => 0

/-- **Issue WALKCHEB-1.** (i) A consistent choice of square roots forces every diagonal entry of
`A` to be a nonnegative real. (ii) `A = (−1/2)` with `d = 1` and the position list `negNu` meets
every other assumption of §4.1, and `|0⟩` is an eigenvector of `H = A` with eigenvalue `−1/2`.
(iii) For every choice of square roots `r j k` of `A*_{jk}`, consistent or not, `T†ST ≠ H` and
`⟨T|0⟩, WT|0⟩⟩ ≠ −1/2`, the top-left entry that Lemma 15 claims. -/
def NegativeDiagonal : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (r : ι → ι → ℂ),
      IsConsistentRoot A r → ∀ j, (A j j).im = 0 ∧ 0 ≤ (A j j).re) ∧
    (negA.IsHermitian ∧ (∀ j k, ‖negA j k‖ ≤ 1) ∧ IsPositionList negA negNu ∧
      mv (hamH 1 negA) (EuclideanSpace.single 0 1) =
        ((-(1 / 2) : ℝ) : ℂ) • EuclideanSpace.single 0 1) ∧
    ∀ r : Fin 1 → Fin 1 → ℂ, (∀ j k, r j k ^ 2 = conj (negA j k)) →
      (isoT 1 negA negNu r)ᴴ * swapOp (Fin 1) * isoT 1 negA negNu r ≠ hamH 1 negA ∧
      ⟪mv (isoT 1 negA negNu r) (EuclideanSpace.single 0 1),
          mv (walkOp 1 negA negNu r) (mv (isoT 1 negA negNu r) (EuclideanSpace.single 0 1))⟫_ℂ ≠
        ((-(1 / 2) : ℝ) : ℂ)

end QCertBench.WALKCHEB
