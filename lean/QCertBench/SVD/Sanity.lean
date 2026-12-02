import QCertBench.SVD.Main
import QCertBench.DENSITY.Model

/-!
# SVD: sanity checks

The statement is not vacuous:
* `outer` agrees with DENSITY's `ketbra` on the diagonal: `|ψ⟩⟨ψ| = outer ψ ψ`;
* the hypotheses of `Eigenvalues` hold together, for a square matrix that is not diagonalizable
  (dW A.5's example `[[0, 1], [0, 0]]`), for a `1 × 2` matrix (rectangular), and with no terms
  at all (`A = 0`, `κ` empty), and for NC's form with `U = V = 1`, `D = diag(d)`;
* they hold for every matrix (`eigenvalues_hyps_all`, from the main theorem), so the claim
  `Eigenvalues` speaks about every complex matrix;
* the values are not trivial: for `[[0, 1], [0, 0]]` the eigenvalues of `A†A` and the singular
  values are `1` and `0` (from the main theorem).
-/

namespace QCertBench.SVD

open Matrix

/-- `outer ψ ψ` is DENSITY's `ketbra ψ`. -/
lemma outer_self {ι : Type*} (ψ : EuclideanSpace ℂ ι) : outer ψ ψ = DENSITY.ketbra ψ := rfl

/-- A one-term family of a unit basis vector is orthonormal. -/
lemma orthonormal_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Orthonormal ℂ (fun _ : Fin 1 => EuclideanSpace.single i (1 : ℂ)) := by
  rw [orthonormal_iff_ite]
  intro a b
  simp [Subsingleton.elim a b]

/-- dW A.5's matrix `[[0, 1], [0, 0]]`, which is not diagonalizable. -/
def nil2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- The hypotheses of the first part of `Eigenvalues` hold for `[[0, 1], [0, 0]]`:
`A = 1 · |e₀⟩⟨e₁|`. -/
lemma eigenvalues_hyps_nil2 :
    (∀ j : Fin 1, 0 ≤ (fun _ => (1 : ℝ)) j) ∧
      Orthonormal ℂ (fun _ : Fin 1 => EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) ∧
      Orthonormal ℂ (fun _ : Fin 1 => EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) ∧
      nil2 = ∑ j : Fin 1, (((fun _ => (1 : ℝ)) j : ℝ) : ℂ) •
        outer ((fun _ => EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) j)
          ((fun _ => EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) j) := by
  refine ⟨fun _ => zero_le_one, orthonormal_single _, orthonormal_single _, ?_⟩
  ext x y
  fin_cases x <;> fin_cases y <;> simp [nil2, outer]

/-- A `1 × 2` matrix. -/
def row12 : Matrix (Fin 1) (Fin 2) ℂ := !![1, 0]

/-- The hypotheses of the first part of `Eigenvalues` hold for the rectangular `[1, 0]`:
`A = 1 · |e₀⟩⟨e₀|` with `e₀ ∈ ℂ¹` on the left and `e₀ ∈ ℂ²` on the right. -/
lemma eigenvalues_hyps_row12 :
    (∀ j : Fin 1, 0 ≤ (fun _ => (1 : ℝ)) j) ∧
      Orthonormal ℂ (fun _ : Fin 1 => EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) ∧
      Orthonormal ℂ (fun _ : Fin 1 => EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) ∧
      row12 = ∑ j : Fin 1, (((fun _ => (1 : ℝ)) j : ℝ) : ℂ) •
        outer ((fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) j)
          ((fun _ => EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) j) := by
  refine ⟨fun _ => zero_le_one, orthonormal_single _, orthonormal_single _, ?_⟩
  ext x y
  fin_cases x
  fin_cases y <;> simp [row12, outer]

/-- The hypotheses of the first part of `Eigenvalues` hold with no terms: the zero matrix, with
`κ` empty. -/
lemma eigenvalues_hyps_zero (m n : Type) [Fintype m] [Fintype n] :
    (∀ j : Fin 0, 0 ≤ (Fin.elim0 j : ℝ)) ∧
      Orthonormal ℂ (Fin.elim0 : Fin 0 → EuclideanSpace ℂ m) ∧
      Orthonormal ℂ (Fin.elim0 : Fin 0 → EuclideanSpace ℂ n) ∧
      (0 : Matrix m n ℂ) = ∑ j : Fin 0, ((Fin.elim0 j : ℝ) : ℂ) •
        outer (Fin.elim0 j : EuclideanSpace ℂ m) (Fin.elim0 j : EuclideanSpace ℂ n) := by
  refine ⟨fun j => j.elim0, ?_, ?_, by simp⟩ <;>
    exact ⟨fun j => j.elim0, fun j => j.elim0⟩

/-- The hypotheses of the second part of `Eigenvalues` hold on every finite index, for every
`d ≥ 0`: `diag(d) = 1 · diag(d) · 1`. -/
lemma eigenvalues_hyps_diagonal (ι : Type) [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    (hd : ∀ j, 0 ≤ d j) :
    (1 : Matrix ι ι ℂ) ∈ unitaryGroup ι ℂ ∧ (1 : Matrix ι ι ℂ) ∈ unitaryGroup ι ℂ ∧
      (∀ j, 0 ≤ d j) ∧
      diagonal (fun j => (d j : ℂ)) = 1 * diagonal (fun j => (d j : ℂ)) * 1 :=
  ⟨one_mem _, one_mem _, hd, by simp⟩

/-- The hypotheses of the first part of `Eigenvalues` hold for every complex matrix. -/
lemma eigenvalues_hyps_all (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) :
    ∃ (k : ℕ) (σ : Fin k → ℝ) (v : Fin k → EuclideanSpace ℂ m) (w : Fin k → EuclideanSpace ℂ n),
      (∀ j, 0 ≤ σ j) ∧ Orthonormal ℂ v ∧ Orthonormal ℂ w ∧
        A = ∑ j, (σ j : ℂ) • outer (v j) (w j) :=
  statement.2.1 m n A

/-- For `[[0, 1], [0, 0]]`, the eigenvalues of `A†A` are `1` and `0`. -/
lemma eigenvalues_nil2 :
    Finset.univ.val.map (isHermitian_conjTranspose_mul_self nil2).eigenvalues = {1, 0} := by
  obtain ⟨h1, h2, h3, h4⟩ := eigenvalues_hyps_nil2
  have h := (statement.2.2.1 (Fin 2) (Fin 2) (Fin 1) nil2 _ _ _ h1 h2 h3 h4).1
  rw [h]
  simp

/-- For `[[0, 1], [0, 0]]`, the singular values are `1` and `0`. -/
lemma singularValues_nil2 :
    Finset.univ.val.map (fun i : Fin (Fintype.card (Fin 2)) =>
      (toEuclideanLin nil2).singularValues i) = {1, 0} := by
  obtain ⟨h1, h2, h3, h4⟩ := eigenvalues_hyps_nil2
  have h := (statement.2.2.1 (Fin 2) (Fin 2) (Fin 1) nil2 _ _ _ h1 h2 h3 h4).2
  rw [h]
  simp

end QCertBench.SVD
