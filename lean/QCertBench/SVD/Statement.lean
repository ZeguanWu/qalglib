import QCertBench.SVD.Model

/-!
# SVD: the singular value decomposition (statement)

Item `SVD` (`items/SVD/ITEM.md`), library block `svd`. The definition `outer` is in
`QCertBench.SVD.Model`. This file states; it proves nothing. `QCertBench.SVD.Main` states
`statement : Statement`, which step 3 proves.

## What is stated

The block: "`A = ∑_j σ_j |v_j⟩⟨w_j|` with `σ_j ≥ 0` and orthonormal `{v_j}`, `{w_j}`. The `σ_j²`
are the eigenvalues of `A†A`." The claims below are what Nielsen–Chuang (`NC`, 10th Anniversary
Edition, §2.1.10, pp. 78–79) and de Wolf (`dW`, arXiv:1907.09415v6, Appendix A.5, pp. 195–196)
state and prove about it, each with its locator. Formulas were checked against rendered PDF pages
(NC pp. 78–79; dW p. 196; HHL arXiv:0811.3171v3 p. 11) on 2026-10-28.

* `MatrixForm`: NC Corollary 2.4, (2.80): "Let `A` be a square matrix. Then there exist unitary
  matrices `U` and `V`, and a diagonal matrix `D` with non-negative entries such that
  `A = UDV`." Square complex matrices over any finite index.
* `OuterProduct`: the block's form `A = ∑_j σ_j |v_j⟩⟨w_j|`, `σ_j ≥ 0`, `{v_j}` and `{w_j}`
  orthonormal (dW A.5: "Equivalently, we can write `A = ∑_i σ_i u_i v_i*`"), for every complex
  `m × n` matrix, square or not (dW A.5: "We will derive this below for an arbitrary (not
  necessarily square) matrix `A`"). The families are orthonormal, not necessarily bases, and
  there are `k` of them for some `k`.
* `Eigenvalues`: the block's second sentence, for every decomposition of either form: the
  eigenvalues of `A†A` (Mathlib's `Matrix.IsHermitian.eigenvalues`, with multiplicity) are the
  `σ_j²` and, if there are fewer than `n` terms, zeros; and the `σ_j` (with the same zeros) are the
  singular values of `A` (Mathlib's `LinearMap.singularValues`, which TRACEDIST uses for the trace
  norm). For NC's form these are the diagonal entries of `D`, which NC calls "the singular values
  of `A`".

Not stated (reading choices R2–R5 in `ITEM.md`): dW's full rectangular form "`U` will be an
`m × m` unitary, `Σ` will be `m × n` (padded with 0s if the rank of `A` is `< m, n`), and `V`
will be an `n × n` unitary" and HHL's form with `M` terms for `A ∈ ℂ^{M×N}`, `M ≤ N` (asserted
without proof, issue SVD-1); NC Theorem 2.3, the polar decomposition (the route of
Corollary 2.4, proved in `Basic.lean` as a lemma, but not a claim of this block); the order
`σ_1 ≥ σ_2 ≥ …` of HHL.
-/

namespace QCertBench.SVD

open Matrix

/-- **NC Corollary 2.4, (2.80)** (singular value decomposition, matrix form). Every square
complex matrix `A` over a finite index `ι` is `A = U D V` with `U`, `V` unitary and `D` diagonal
with non-negative real entries `d_j`. -/
def MatrixForm : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ),
    ∃ U ∈ unitaryGroup ι ℂ, ∃ V ∈ unitaryGroup ι ℂ, ∃ d : ι → ℝ,
      (∀ j, 0 ≤ d j) ∧ A = U * diagonal (fun j => (d j : ℂ)) * V

/-- **The block's form** (dW Appendix A.5: "`A = ∑_i σ_i u_i v_i*`"). Every complex `m × n`
matrix `A`, over any finite row and column indices, is `A = ∑_{j<k} σ_j |v_j⟩⟨w_j|` for some `k`,
with `σ_j ≥ 0`, `{v_j}` orthonormal in `ℂ^m` and `{w_j}` orthonormal in `ℂ^n`. -/
def OuterProduct : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ),
    ∃ (k : ℕ) (σ : Fin k → ℝ) (v : Fin k → EuclideanSpace ℂ m) (w : Fin k → EuclideanSpace ℂ n),
      (∀ j, 0 ≤ σ j) ∧ Orthonormal ℂ v ∧ Orthonormal ℂ w ∧
        A = ∑ j, (σ j : ℂ) • outer (v j) (w j)

/-- **"The `σ_j²` are the eigenvalues of `A†A`"** (the block; dW A.5: "the entries `σ_i` of the
matrix `Σ = √D` are called the singular values of `A`", with `D` the eigenvalues of `A*A`; NC
Corollary 2.4: "The diagonal elements of `D` are called the singular values of `A`"). As
multisets, with multiplicity:
* for every decomposition `A = ∑_{j∈κ} σ_j |v_j⟩⟨w_j|` of an `m × n` matrix in the block's form
  (`σ_j ≥ 0`, `{v_j}` and `{w_j}` orthonormal, any finite index `κ` of the terms), the
  eigenvalues of `A†A` are the `σ_j²` and `n − |κ|` zeros, and the first `n` singular values of
  `A` are the `σ_j` and `n − |κ|` zeros;
* for every decomposition `A = U D V` of a square matrix in NC's form, the eigenvalues of `A†A`
  are the `d_j²`, and the singular values of `A` are the `d_j`. -/
def Eigenvalues : Prop :=
  (∀ (m n κ : Type) [Fintype m] [Fintype n] [Fintype κ] [DecidableEq m] [DecidableEq n]
      (A : Matrix m n ℂ) (σ : κ → ℝ) (v : κ → EuclideanSpace ℂ m) (w : κ → EuclideanSpace ℂ n),
      (∀ j, 0 ≤ σ j) → Orthonormal ℂ v → Orthonormal ℂ w →
      A = ∑ j, (σ j : ℂ) • outer (v j) (w j) →
      Finset.univ.val.map (isHermitian_conjTranspose_mul_self A).eigenvalues =
          Finset.univ.val.map (fun j => σ j ^ 2) +
            Multiset.replicate (Fintype.card n - Fintype.card κ) 0 ∧
        Finset.univ.val.map (fun i : Fin (Fintype.card n) => (toEuclideanLin A).singularValues i) =
          Finset.univ.val.map σ + Multiset.replicate (Fintype.card n - Fintype.card κ) 0) ∧
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A U V : Matrix ι ι ℂ) (d : ι → ℝ),
      U ∈ unitaryGroup ι ℂ → V ∈ unitaryGroup ι ℂ → (∀ j, 0 ≤ d j) →
      A = U * diagonal (fun j => (d j : ℂ)) * V →
      Finset.univ.val.map (isHermitian_conjTranspose_mul_self A).eigenvalues =
          Finset.univ.val.map (fun j => d j ^ 2) ∧
        Finset.univ.val.map (fun i : Fin (Fintype.card ι) => (toEuclideanLin A).singularValues i) =
          Finset.univ.val.map d)

/-- The statement of item `SVD`: NC's matrix form, the block's outer-product form, and the
eigenvalues of `A†A`. -/
def Statement : Prop :=
  MatrixForm ∧ OuterProduct ∧ Eigenvalues

end QCertBench.SVD
