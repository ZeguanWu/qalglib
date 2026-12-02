import QCertBench.SVD.Basic

/-!
# PINVSTATE: the pseudoinverse, the column space and the pseudoinverse state (definitions, frozen)

Item `PINVSTATE` (`items/PINVSTATE/ITEM.md`), library block `pinvstate` (family LSQ). This file only
defines; the item claims no theorem (scope option B+, decided by the coordinating session on
2026-11-15).
* CGJ's proof of Corollary 31 is one line resting on Theorem 30's proof. Item VTQLSA's option A
  does not claim Theorem 30's correctness or total, and the line does not treat the part of `|ψ⟩`
  outside the column space (issue PINVSTATE-1).
* Footnote 21's extension to non-Hermitian matrices is asserted (issue PINVSTATE-2).

Later items (GLSSOLVER, and any version of Corollary 31 the owner decides on) import this file.
`QCertBench.PINVSTATE.Sanity` checks the definitions; its lemmas are not claims of the item.

## Source

S. Chakraborty, A. Gilyén, S. Jeffery, arXiv:1804.01973v2 (`CGJ`; SHA-256 `027b35ba…b634f2`):
* p. 12, §2.1: "For `A ∈ ℂ^{M×N}`, let `A_{i,·}` denote the `i`-th row of `A`, `row(A)` the span
  of the rows of `A`, and `col(A) = row(Aᵀ)`"; and "For `A ∈ ℂ^{M×N}` with singular value
  decomposition `A = ∑_i σ_i |u_i⟩⟨v_i|`, we define the Moore-Penrose pseudoinverse of `A` by
  `A⁺ = ∑_i σ_i⁻¹ |v_i⟩⟨u_i|`";
* p. 37, Corollary 31: "Let `κ ≥ 2`, and `H` be an `N × N` Hermitian matrix such that the
  non-zero eigenvalues of `H` lie in the range `[−1, −1/κ] ∪ [1/κ, 1]`", "a state `|ψ⟩` … such
  that `‖Π_col(H)|ψ⟩‖ ≥ √γ`", "a state that is `ε`-close to `H⁺|ψ⟩/‖H⁺|ψ⟩‖`".

## Representation (reading choices R2–R5 in `ITEM.md`)

* **Matrices and vectors.** Matrices are complex and `m × n`, over any finite index types
  (`Fin M` and `Fin N` for `ℂ^{M×N}`). Vectors are in `EuclideanSpace ℂ m`, and a matrix acts by
  `Matrix.toEuclideanLin`. For a square qubit matrix this is CIRCUIT's `act`.
* **`SVDecomp A`** is a singular value decomposition in CGJ's notation:
  - `A = ∑_{i<k} σ_i |u_i⟩⟨v_i|` with `σ_i > 0`, `{u_i}` orthonormal in `ℂ^m` and `{v_i}`
    orthonormal in `ℂ^n`;
  - `|u⟩⟨v|` is item SVD's `outer`;
  - every matrix has one, by item SVD's proved `exists_outer_pos` (de Wolf A.5 with the zero terms
    dropped), and `SVDecomp.some` picks one.
* **`pinv A`** is CGJ's `A⁺ = ∑_i σ_i⁻¹ |v_i⟩⟨u_i|` for that decomposition. `Sanity.lean` shows that
  every decomposition in item SVD's form, zero singular values included, gives the same matrix,
  through Penrose's equations and their uniqueness; it is not assumed here.
* **`colSpace A`** is CGJ's `col(A) = row(Aᵀ)`, the span of the rows of `Aᵀ`. **`colProj A`** is
  the orthogonal projector `Π_col(A)` onto it, Mathlib's `Submodule.starProjection`, as an `m × m`
  matrix.
* **Corollary 31's hypotheses and target.** `IsPinvMatrix κ H` and `ColOverlap γ H ψ` are its
  hypotheses on `H` and on `|ψ⟩`; `pinvState H ψ = H⁺|ψ⟩/‖H⁺|ψ⟩‖` is its target.
-/

namespace QCertBench.PINVSTATE

open Matrix
open scoped InnerProductSpace

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **A singular value decomposition** in CGJ's notation (p. 12, "`A = ∑_i σ_i |u_i⟩⟨v_i|`"): `k`
terms with `σ_i > 0`, `{u_i}` orthonormal in `ℂ^m`, `{v_i}` orthonormal in `ℂ^n`, and
`A = ∑_{i<k} σ_i |u_i⟩⟨v_i|` (item SVD's `outer`). -/
structure SVDecomp (A : Matrix m n ℂ) where
  /-- The number of terms. -/
  k : ℕ
  /-- The singular values `σ_i`. -/
  σ : Fin k → ℝ
  /-- The left singular vectors `|u_i⟩ ∈ ℂ^m`. -/
  u : Fin k → EuclideanSpace ℂ m
  /-- The right singular vectors `|v_i⟩ ∈ ℂ^n`. -/
  v : Fin k → EuclideanSpace ℂ n
  σ_pos : ∀ i, 0 < σ i
  orthonormal_u : Orthonormal ℂ u
  orthonormal_v : Orthonormal ℂ v
  eq_sum : A = ∑ i, (σ i : ℂ) • SVD.outer (u i) (v i)

/-- A fixed singular value decomposition of `A`. One exists by item SVD's proved
`exists_outer_pos` (de Wolf, arXiv:1907.09415v6, Appendix A.5, with the terms `σ_i = 0`
dropped). -/
noncomputable def SVDecomp.some (A : Matrix m n ℂ) : SVDecomp A :=
  Classical.choice <| by
    obtain ⟨k, σ, u, v, hσ, hu, hv, hA⟩ := SVD.exists_outer_pos A
    exact ⟨⟨k, σ, u, v, hσ, hu, hv, hA⟩⟩

/-- **CGJ's pseudoinverse formula for a given decomposition** (p. 12): `∑_i σ_i⁻¹ |v_i⟩⟨u_i|`, an
`n × m` matrix. -/
noncomputable def SVDecomp.pinvOf {A : Matrix m n ℂ} (d : SVDecomp A) : Matrix n m ℂ :=
  ∑ i, ((d.σ i : ℂ))⁻¹ • SVD.outer (d.v i) (d.u i)

/-- **The Moore–Penrose pseudoinverse** `A⁺` (CGJ p. 12, "`A⁺ = ∑_i σ_i⁻¹ |v_i⟩⟨u_i|`"), for the
decomposition `SVDecomp.some A`. Any other decomposition gives the same matrix
(`Sanity.pinv_eq_of_decomp`). -/
noncomputable def pinv (A : Matrix m n ℂ) : Matrix n m ℂ :=
  (SVDecomp.some A).pinvOf

/-- **The column space** `col(A) = row(Aᵀ)` (CGJ p. 12): the span in `ℂ^m` of the rows of `Aᵀ`,
that is, of the columns of `A`. -/
def colSpace (A : Matrix m n ℂ) : Submodule ℂ (EuclideanSpace ℂ m) :=
  Submodule.span ℂ (Set.range fun j : n => (WithLp.toLp 2 (Aᵀ j) : EuclideanSpace ℂ m))

/-- **The projector `Π_col(A)`** (CGJ p. 37): the orthogonal projector of `ℂ^m` onto `col(A)`
(Mathlib's `Submodule.starProjection`), as an `m × m` matrix. -/
noncomputable def colProj (A : Matrix m n ℂ) : Matrix m m ℂ :=
  Matrix.toEuclideanLin.symm
    ((colSpace A).starProjection : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m)

/-- **Corollary 31's matrix** (CGJ p. 37): "Let `κ ≥ 2`, and `H` be an `N × N` Hermitian matrix
such that the non-zero eigenvalues of `H` lie in the range `[−1, −1/κ] ∪ [1/κ, 1]`". The
eigenvalues of a Hermitian matrix are its real spectrum, as in item QLSP's `IsQLSPMatrix`. -/
def IsPinvMatrix (κ : ℝ) (H : Matrix n n ℂ) : Prop :=
  2 ≤ κ ∧ H.IsHermitian ∧ spectrum ℝ H \ {0} ⊆ Set.Icc (-1) (-κ⁻¹) ∪ Set.Icc κ⁻¹ 1

/-- **Corollary 31's condition on the input** (CGJ p. 37): `‖Π_col(H)|ψ⟩‖ ≥ √γ`. -/
def ColOverlap (γ : ℝ) (H : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) : Prop :=
  √γ ≤ ‖toEuclideanLin (colProj H) ψ‖

/-- **The pseudoinverse state** `A⁺|ψ⟩/‖A⁺|ψ⟩‖` (CGJ p. 37, Corollary 31's target
`H⁺|ψ⟩/‖H⁺|ψ⟩‖`), in the form of item QLSP's `solState`. It is defined for every `m × n` matrix, so
that it also covers a least-squares target `X⁺|y⟩/‖X⁺|y⟩‖`. -/
noncomputable def pinvState (A : Matrix m n ℂ) (ψ : EuclideanSpace ℂ m) : EuclideanSpace ℂ n :=
  ((‖toEuclideanLin (pinv A) ψ‖ : ℂ))⁻¹ • toEuclideanLin (pinv A) ψ

end QCertBench.PINVSTATE
