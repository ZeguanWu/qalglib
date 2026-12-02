import QCertBench.TRACEDIST.Main

/-!
# TRACEDIST: sanity checks

The statement is not vacuous:
* its hypotheses hold together on every nonempty finite index: unit vectors `u, v` with
  `α, β ≥ 0` (`PureStates`), density operators `ρ, σ` (`Hermitian`), and Hermitian matrices;
* the square root in `traceNorm` is NC's "positive square root of `A†A`": `√(A*A)` is positive
  semidefinite and squares to `A*A` (`sqrt_posSemidef`);
* the values are not trivial: a pure state is at distance `0` from itself, orthogonal basis
  states are at distance `1`, and `|0⟩`, `|+⟩` are at distance `1/√2` (from the main theorem).
-/

namespace QCertBench.TRACEDIST

open Matrix QCertBench.DENSITY

variable (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A unit vector exists on every nonempty finite index. -/
lemma exists_unit : ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 :=
  ⟨EuclideanSpace.single (Classical.arbitrary ι) 1, by simp⟩

/-- The hypotheses of `PureStates` hold together, for every `α, β ≥ 0`. -/
lemma pureStates_hyps (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∃ u v : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ 0 ≤ α ∧ 0 ≤ β :=
  let ⟨u, hu⟩ := exists_unit ι
  ⟨u, u, hu, hu, hα, hβ⟩

/-- The hypotheses of the density part of `Hermitian` hold together. -/
lemma hermitian_hyps : ∃ ρ σ : Matrix ι ι ℂ, IsDensity ρ ∧ IsDensity σ :=
  let ⟨u, hu⟩ := exists_unit ι
  ⟨ketbra u, ketbra u, isDensity_ketbra hu, isDensity_ketbra hu⟩

section Sqrt

open scoped MatrixOrder ComplexOrder

/-- NC (9.11)'s `|A| = √(A†A)`, "the positive square root of `A†A`": the matrix `√(A*A)` in
`traceNorm` is positive semidefinite and squares to `A*A` (it is Mathlib's `CFC.sqrt (A*A)`). -/
lemma sqrt_posSemidef {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) :
    (cfc Real.sqrt (Aᴴ * A)).PosSemidef ∧
      cfc Real.sqrt (Aᴴ * A) * cfc Real.sqrt (Aᴴ * A) = Aᴴ * A := by
  have h0 : 0 ≤ Aᴴ * A := Matrix.nonneg_iff_posSemidef.2 (posSemidef_conjTranspose_mul_self A)
  have h : cfc Real.sqrt (Aᴴ * A) = CFC.sqrt (Aᴴ * A) := by
    rw [CFC.sqrt_eq_real_sqrt _ h0, cfcₙ_eq_cfc]
  rw [h]
  exact ⟨Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _), CFC.sqrt_mul_sqrt_self _ h0⟩

end Sqrt

section Examples

open scoped InnerProductSpace

omit [Nonempty ι] in
/-- A pure state is at trace distance `0` from itself. -/
lemma traceDist_ketbra_self {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) :
    traceDist (ketbra u) (ketbra u) = 0 := by
  rw [(statement.2.2 ι u u hu hu).2.2, inner_self_eq_norm_sq_to_K, hu]
  simp

omit [Nonempty ι] in
/-- Orthogonal basis states are at trace distance `1`. -/
lemma traceDist_single {i j : ι} (hij : i ≠ j) :
    traceDist (ketbra (EuclideanSpace.single i (1 : ℂ))) (ketbra (EuclideanSpace.single j 1)) =
      1 := by
  rw [(statement.2.2 ι _ _ (by simp) (by simp)).2.2, EuclideanSpace.inner_single_left]
  simp [hij]

/-- `|+⟩ = (|0⟩ + |1⟩)/√2`. -/
noncomputable def plus : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![((√2 : ℝ) : ℂ)⁻¹, ((√2 : ℝ) : ℂ)⁻¹]

lemma norm_plus : ‖plus‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [plus, Matrix.cons_val_zero, Matrix.cons_val_one, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num

/-- `D(|0⟩⟨0|, |+⟩⟨+|) = 1/√2`. -/
lemma traceDist_zero_plus :
    traceDist (ketbra (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))) (ketbra plus) = (√2)⁻¹ := by
  rw [(statement.2.2 (Fin 2) _ _ (by simp) norm_plus).2.2, EuclideanSpace.inner_single_left]
  simp only [plus, map_one, one_mul, Matrix.cons_val_zero, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, Real.sqrt_inv]

end Examples

end QCertBench.TRACEDIST
