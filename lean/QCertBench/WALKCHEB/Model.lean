import QCertBench.QUBITIZATION.Basic
import QCertBench.HAMSIM.Sparse

/-!
# WALKCHEB: Childs' quantum walk (definitions)

Item `WALKCHEB` (`items/WALKCHEB/ITEM.md`), library block `walkcheb`. This file only defines; it
states and proves nothing. `QCertBench.WALKCHEB.Statement` states the claims. Every definition below
is part of the frozen statement of item `WALKCHEB`.

## Source

A. M. Childs, R. Kothari, R. D. Somma, *Quantum algorithm for systems of linear equations with
exponentially improved dependence on precision*, arXiv:1511.02306v2 (library source `CKS`), §4.1,
pp. 16–18, read on rendered pages on 2026-11-03. The oracle `𝒫_A` is §1.1, Eqs. (1)–(2), pp. 2–3.

* §4.1 (p. 16): "Let `A` be a `d`-sparse `N × N` Hamiltonian with `‖A‖_max ≤ 1`." The states, Eq.
  (56): `|ψ_j⟩ := |j⟩ ⊗ (1/√d) ∑_{k ∈ [N] : A_{jk} ≠ 0} (√(A*_{jk}) |k⟩ + √(1 − |A_{jk}|) |k + N⟩)`
  in `ℂ^{2N} ⊗ ℂ^{2N}`. "Our results hold for any consistent choice of square root that ensures
  `√(A*_{jk}) (√(A_{jk}))* = A*_{jk}`." "We assume in (56) that the oracle returns exactly `d`
  nonzero entries for a given `j`. … On these additional values of `k`, the oracle will return the
  value of `A_{jk}` to be `0`, but these entries will contribute to the state in (56) due to the term
  `√(1 − |A_{jk}|) |k + N⟩`."
* Eq. (57): `T := ∑_{j ∈ [N]} |ψ_j⟩⟨j|`. "We define a swap operator on the walk space by
  `S|j, k⟩ = |k, j⟩` for all `j, k ∈ [2N]`. Finally, the walk operator is `W := S(2TT† − 𝟙)`."
* p. 17: "It will be convenient to consider the matrix `H := A/d`."
* Proof of Lemma 15, Eq. (58): `ST|λ⟩ = λT|λ⟩ + √(1 − λ²)|⊥_λ⟩`, where `|⊥_λ⟩` is "a state
  orthogonal to `T|λ⟩` in `span{T|λ⟩, ST|λ⟩}`".
* Lemma 16 (p. 17): `Wⁿ = [[𝒯_n(λ), −√(1 − λ²) 𝒰_{n−1}(λ)], [√(1 − λ²) 𝒰_{n−1}(λ), 𝒯_n(λ)]]`.
* §1.1, Eq. (1) (p. 2): `𝒫_A` performs `|j, ℓ⟩ ↦ |j, ν(j, ℓ)⟩` for `j ∈ [N]`, `ℓ ∈ [d]`, where
  "`ν : [N] × [d] → [N]` computes the row index of the `ℓ`th nonzero entry of the `j`th column";
  Eq. (2) (p. 3): `|j, k, z⟩ ↦ |j, k, z ⊕ A_{jk}⟩`.

## Model (each point is a reading choice in `ITEM.md`)

* **Indices.** `[N]` is any finite type `ι` with decidable equality. `[2N]` is `ι ⊕ ι`:
  `Sum.inl k` is `|k⟩` and `Sum.inr k` is `|k + N⟩` (R2). The walk space `ℂ^{2N} ⊗ ℂ^{2N}` is the
  Euclidean space on `(ι ⊕ ι) × (ι ⊕ ι)`, the label `(a, b)` being `|a⟩ ⊗ |b⟩`.
* **The oracle's positions** (`IsPositionList`). The states (56) use the oracle only through the
  positions `ν(j, ℓ)`, `ℓ ∈ [d]`, it returns for row `j` (map (1)): by the assumption after (56),
  exactly `d` distinct positions, which include every `k` with `A_{jk} ≠ 0` (R3). The quantum oracle
  `𝒫_A` itself does not occur in Lemmas 15–16; its use to implement `W` is cited (R9).
* **The square roots** (`IsConsistentRoot`). `r j k` is the `√(A*_{jk})` in `|ψ_j⟩`. CKS's condition
  `√(A*_{jk}) (√(A_{jk}))* = A*_{jk}` reads `r j k · conj (r k j) = conj (A j k)`: the `√(A_{jk})` is
  the root that `|ψ_k⟩` uses for its entry `(k, j)`, whose square is `A*_{kj} = A_{jk}` (R4).
  Such a choice exists only when every diagonal entry of `A` is a nonnegative real
  (`Statement.NegativeDiagonal`, issue WALKCHEB-1).
* **`T`** (`isoT`) is the matrix whose column `j` is `|ψ_j⟩`, that is `∑_j |ψ_j⟩⟨j|`; `S`
  (`swapOp`) swaps the two labels; `W` (`walkOp`) is `S(2TT† − 𝟙)`; `H` (`hamH`) is `A/d`.
* **`|⊥_λ⟩`** (`perpVec`) is solved from (58): `(ST|λ⟩ − λT|λ⟩)/√(1 − λ²)`. For `|λ| = 1` it is `0`,
  as CKS define it after (71), since Lean's `0⁻¹` is `0`.
* **Lemma 16's matrix** is item `QUBITIZATION`'s `rotBlock λ`, the same `2 × 2` matrix
  `[[λ, −√(1 − λ²)], [√(1 − λ²), λ]]` with complex entries; its powers are `powBlock`, with Mathlib's
  `ℤ`-indexed Chebyshev polynomials `Polynomial.Chebyshev.T ℂ`, `U ℂ` evaluated at `λ` (R7).
* Vectors are acted on by item `QUBITIZATION`'s `mv` (a matrix, rectangular or not, on Euclidean
  vectors).
-/

namespace QCertBench.WALKCHEB

open Matrix
open QCertBench.QUBITIZATION (mv)
open scoped ComplexConjugate

noncomputable section

/-! ## The walk space -/

/-- Basis labels of `ℂ^{2N}`: `Sum.inl k` is `|k⟩` and `Sum.inr k` is `|k + N⟩`, `k ∈ [N]`. -/
abbrev Dbl (ι : Type*) : Type _ := ι ⊕ ι

/-- Basis labels `|a, b⟩ = |a⟩ ⊗ |b⟩`, `a, b ∈ [2N]`, of the walk space `ℂ^{2N} ⊗ ℂ^{2N}`. -/
abbrev WalkIdx (ι : Type*) : Type _ := Dbl ι × Dbl ι

/-- The walk space `ℂ^{2N} ⊗ ℂ^{2N}`. -/
abbrev WalkSpace (ι : Type*) : Type _ := EuclideanSpace ℂ (WalkIdx ι)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The basis state `|a⟩ ⊗ |b⟩` of the walk space. -/
def ketJK (a b : Dbl ι) : WalkSpace ι :=
  EuclideanSpace.single (a, b) 1

/-! ## The input -/

/-- **CKS Eq. (1) and the assumption after Eq. (56).** `ν j ℓ`, `ℓ ∈ [d]`, are the positions that
the oracle returns for row `j`: `d` distinct positions (the extra ones hold the value `0`), among them
every `k` with `A_{jk} ≠ 0`. -/
def IsPositionList {d : ℕ} (A : Matrix ι ι ℂ) (ν : ι → Fin d → ι) : Prop :=
  (∀ j, Function.Injective (ν j)) ∧ ∀ j k, A j k ≠ 0 → ∃ ℓ, ν j ℓ = k

/-- **CKS p. 16, after Eq. (56): a consistent choice of square root.** `r j k` is the `√(A*_{jk})`
used in `|ψ_j⟩`: its square is `A*_{jk}`, and `√(A*_{jk}) (√(A_{jk}))* = A*_{jk}`, where `√(A_{jk})`
is `r k j`, the root of `A*_{kj} = A_{jk}` used in `|ψ_k⟩`. -/
def IsConsistentRoot (A : Matrix ι ι ℂ) (r : ι → ι → ℂ) : Prop :=
  ∀ j k, r j k ^ 2 = conj (A j k) ∧ r j k * conj (r k j) = conj (A j k)

/-- **The setting of CKS §4.1.** `A` is an `N × N` Hamiltonian (Hermitian) with `‖A‖_max ≤ 1`,
`d > 0`, the oracle's positions `ν` list `d` distinct positions of each row including its nonzero
entries (so `A` is `d`-sparse), and `r` is a consistent choice of square roots. -/
def IsInput (d : ℕ) (A : Matrix ι ι ℂ) (ν : ι → Fin d → ι) (r : ι → ι → ℂ) : Prop :=
  0 < d ∧ A.IsHermitian ∧ (∀ j k, ‖A j k‖ ≤ 1) ∧ IsPositionList A ν ∧ IsConsistentRoot A r

/-! ## The walk -/

/-- **CKS Eq. (56)**: `|ψ_j⟩ = |j⟩ ⊗ (1/√d) ∑_ℓ (√(A*_{jk}) |k⟩ + √(1 − |A_{jk}|) |k + N⟩)`, the sum
over the `d` positions `k = ν(j, ℓ)` that the oracle returns. -/
def psi (d : ℕ) (A : Matrix ι ι ℂ) (ν : ι → Fin d → ι) (r : ι → ι → ℂ) (j : ι) : WalkSpace ι :=
  ((Real.sqrt d : ℝ) : ℂ)⁻¹ • ∑ ℓ : Fin d,
    (r j (ν j ℓ) • ketJK (Sum.inl j) (Sum.inl (ν j ℓ)) +
      ((Real.sqrt (1 - ‖A j (ν j ℓ)‖) : ℝ) : ℂ) • ketJK (Sum.inl j) (Sum.inr (ν j ℓ)))

/-- **CKS Eq. (57)**: `T = ∑_j |ψ_j⟩⟨j|`, the matrix whose column `j` is `|ψ_j⟩`. -/
def isoT (d : ℕ) (A : Matrix ι ι ℂ) (ν : ι → Fin d → ι) (r : ι → ι → ℂ) :
    Matrix (WalkIdx ι) ι ℂ :=
  Matrix.of fun x j => psi d A ν r j x

/-- **CKS p. 16**: the swap `S|a, b⟩ = |b, a⟩`, `a, b ∈ [2N]`. -/
def swapOp (ι : Type*) [DecidableEq ι] : Matrix (WalkIdx ι) (WalkIdx ι) ℂ :=
  Matrix.of fun x y => if x = y.swap then 1 else 0

/-- **CKS p. 16**: the walk operator `W = S(2TT† − 𝟙)`. -/
def walkOp (d : ℕ) (A : Matrix ι ι ℂ) (ν : ι → Fin d → ι) (r : ι → ι → ℂ) :
    Matrix (WalkIdx ι) (WalkIdx ι) ℂ :=
  swapOp ι * ((2 : ℂ) • (isoT d A ν r * (isoT d A ν r)ᴴ) - 1)

/-- **CKS p. 17**: `H = A/d`. -/
def hamH (d : ℕ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((d : ℂ))⁻¹ • A

/-- **CKS Eq. (58)**, solved for `|⊥_λ⟩`: `(ST|λ⟩ − λT|λ⟩)/√(1 − λ²)`, for the eigenvector `x` of
`H` with eigenvalue `λ = l`. It is `0` when `|λ| = 1`, as CKS define it after Eq. (71). -/
def perpVec (d : ℕ) (A : Matrix ι ι ℂ) (ν : ι → Fin d → ι) (r : ι → ι → ℂ) (l : ℝ)
    (x : EuclideanSpace ℂ ι) : WalkSpace ι :=
  ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ)⁻¹ •
    (mv (swapOp ι) (mv (isoT d A ν r) x) - (l : ℂ) • mv (isoT d A ν r) x)

/-- **The right side of CKS Lemma 16**:
`[[𝒯_n(λ), −√(1 − λ²) 𝒰_{n−1}(λ)], [√(1 − λ²) 𝒰_{n−1}(λ), 𝒯_n(λ)]]`, with Mathlib's `ℤ`-indexed
Chebyshev polynomials of the first and second kind evaluated at `λ = l`. -/
def powBlock (l : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Polynomial.Chebyshev.T ℂ (n : ℤ)).eval (l : ℂ),
      -(((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) *
        (Polynomial.Chebyshev.U ℂ ((n : ℤ) - 1)).eval (l : ℂ));
    ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) * (Polynomial.Chebyshev.U ℂ ((n : ℤ) - 1)).eval (l : ℂ),
      (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval (l : ℂ)]

end

end QCertBench.WALKCHEB
