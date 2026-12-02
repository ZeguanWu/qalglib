import QCertBench.FIDELITY.Main
import QCertBench.DENSITY.Basic

/-!
# FIDELITY: the hypotheses can hold, and the definition gives the expected values

* The hypotheses of every claim hold together (`hyps_density`, `hyps_isometry`,
  `hyps_isometry_of_card_le`, `hyps_unitary`, `exists_unit`): on every nonempty finite index there
  are density operators and unit vectors, and isometries exist for every allowed pair of dimensions.
* On a positive semidefinite `P`, `cfc Real.sqrt P` is positive semidefinite, squares to `P` and
  is Mathlib's `CFC.sqrt P` (`sqrt_posSemidef`): the positive square root the sources mean.
* The values are not trivial (all from the theorems behind the main statement):
  * **orthogonal pure states**: `F = 0` (`fidelity_single_ne`);
  * **a non-commuting pair with a singular `√ρ σ √ρ`**: `ρ = |0⟩⟨0|` and a mixed `σ` with
    `ρσ ≠ σρ`, with `F = √(3/4)` (`noncomm_ne`, `fidelity_noncomm`, `singular_noncomm`);
  * **a non-commuting pure pair**: `|0⟩, |+⟩`, with `F = 1/√2` (`fidelity_zero_plus`);
  * **the maximally mixed state**: `F(I/d, I/d) = 1` and `F(I/d, vv*) = 1/√d` for unit `v`
    (`isDensity_maxMixed`, `fidelity_maxMixed_self`, `fidelity_maxMixed_ketbra`);
  * **commuting states**: `F(diag r, diag s) = ∑_i √(r_i s_i)`, NC (9.57), a mixed-state value
    that separates `F` from `F²` (`fidelity_diagonal`);
  * **dimension 1**: the only density operator is `1`, and `F = 1` (`fidelity_dim_one`);
  * **the empty index**: there is no density operator, and every positive semidefinite pair has
    `F = 0`, so the bound `F² ≤ Tr P Tr Q` is `0 ≤ 0` (`not_isDensity_empty`, `fidelity_empty`).
* **The relation to the other conventions** (`ITEM.md`, R5, FID-1): `F(ρ, vv*)² = Tr(ρ vv*)`, the
  quantity Winter and Flammia–Liu call fidelity (`fidelity_sq_ketbra`), and NC (9.99) for pure
  states, `D = √(1 − F²)` (`traceDist_eq_sqrt_one_sub_fidelity_sq`).
-/

namespace QCertBench.FIDELITY

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST
open scoped InnerProductSpace ComplexOrder

noncomputable section

section Hypotheses

variable (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A unit vector exists on every nonempty finite index. -/
lemma exists_unit : ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 :=
  ⟨EuclideanSpace.single (Classical.arbitrary ι) 1, by simp⟩

/-- Density operators exist on every nonempty finite index, in both arguments, pure or not. -/
lemma hyps_density : ∃ ρ σ : Matrix ι ι ℂ, IsDensity ρ ∧ IsDensity σ := by
  obtain ⟨u, hu⟩ := exists_unit ι
  exact ⟨ketbra u, ketbra u, isDensity_ketbra hu, isDensity_ketbra hu⟩

/-- The unitary hypotheses hold together. -/
lemma hyps_unitary :
    ∃ U ρ σ : Matrix ι ι ℂ, U ∈ unitaryGroup ι ℂ ∧ IsDensity ρ ∧ IsDensity σ := by
  obtain ⟨ρ, σ, hρ, hσ⟩ := hyps_density ι
  exact ⟨1, ρ, σ, one_mem _, hρ, hσ⟩

end Hypotheses

/-- The isometry hypothesis holds for a proper isometry: the embedding of `ℂ^1` in `ℂ^2`. -/
lemma hyps_isometry :
    ∃ V : Matrix (Fin 2) (Fin 1) ℂ, Vᴴ * V = 1 := by
  refine ⟨!![1; 0], ?_⟩
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The isometry hypotheses hold for every pair of dimensions TQI's statement 7 allows
(`dim(Y) ≥ dim(X)`), with a coordinate embedding. Added 2026-11-01 for note 1 of Astra's review,
from its `ReviewerGeometry.lean`. -/
lemma hyps_isometry_of_card_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (h : Fintype.card n ≤ Fintype.card m) :
    ∃ (V : Matrix m n ℂ) (P Q : Matrix n n ℂ),
      Vᴴ * V = 1 ∧ P.PosSemidef ∧ Q.PosSemidef := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨(1 : Matrix m m ℂ).submatrix id e, 0, 0, ?_, PosSemidef.zero, PosSemidef.zero⟩
  rw [conjTranspose_submatrix, conjTranspose_one]
  calc (1 : Matrix m m ℂ).submatrix e id * (1 : Matrix m m ℂ).submatrix id e
      = ((1 : Matrix m m ℂ) * 1).submatrix e e :=
        (submatrix_mul _ _ e id e Function.bijective_id).symm
    _ = 1 := by simp

section Sqrt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped MatrixOrder in
/-- On a positive semidefinite `P`, `cfc Real.sqrt P` is Mathlib's `CFC.sqrt P`: it is positive
semidefinite and its square is `P`. -/
lemma sqrt_posSemidef {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    cfc Real.sqrt P = CFC.sqrt P ∧ (cfc Real.sqrt P).PosSemidef ∧
      cfc Real.sqrt P * cfc Real.sqrt P = P :=
  ⟨sqrt_eq_cfcSqrt hP, posSemidef_sqrt hP, sqrt_mul_sqrt hP⟩

end Sqrt

section Conventions

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `F(ρ, vv*)² = Tr(ρ vv*)`: the squared convention of Winter and Flammia–Liu, when one state is
pure. -/
theorem fidelity_sq_ketbra {P : Matrix ι ι ℂ} (hP : P.PosSemidef) (v : EuclideanSpace ℂ ι) :
    fidelity P (ketbra v) ^ 2 = (trace (P * ketbra v)).re := by
  rw [fidelity_ketbra hP v, Real.sq_sqrt ?_, dotProduct_mulVec_eq_trace]
  exact (Complex.le_def.1 (hP.dotProduct_mulVec_nonneg v.ofLp)).1

/-- NC (9.99): for unit vectors, `D(uu*, vv*) = √(1 − F(uu*, vv*)²)`. -/
theorem traceDist_eq_sqrt_one_sub_fidelity_sq {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) :
    traceDist (ketbra u) (ketbra v) = √(1 - fidelity (ketbra u) (ketbra v) ^ 2) := by
  rw [fidelity_ketbra_ketbra, (TRACEDIST.pureStates_claim ι u v hu hv).2.2]

end Conventions

section Examples

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Orthogonal basis states have fidelity `0`. -/
lemma fidelity_single_ne {i j : ι} (h : i ≠ j) :
    fidelity (ketbra (EuclideanSpace.single i (1 : ℂ))) (ketbra (EuclideanSpace.single j 1)) = 0 := by
  rw [fidelity_ketbra_ketbra, EuclideanSpace.inner_single_left]
  simp [h.symm]

/-- The Fin 2 mixed state of the non-commuting example. -/
def sigmaEx : Matrix (Fin 2) (Fin 2) ℂ := !![3 / 4, 1 / 4; 1 / 4, 1 / 4]

/-- `|0⟩`. -/
def ket0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1

lemma ketbra_ket0 : ketbra ket0 = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ketbra_apply, ket0]

/-- `σ` is a density operator of rank 2: `σ = (1/4) (1, 1)(1, 1)* + (1/2) |0⟩⟨0|`. -/
lemma isDensity_sigmaEx : IsDensity sigmaEx := by
  have h : sigmaEx = ((1 / 4 : ℝ) : ℂ) • ketbra (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℂ (Fin 2)) +
      ((1 / 2 : ℝ) : ℂ) • ketbra ket0 := by
    rw [ketbra_ket0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sigmaEx, ketbra_apply]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [h]
    refine ((posSemidef_ketbra _).smul ?_).add ((posSemidef_ketbra _).smul ?_) <;>
      (rw [Complex.zero_le_real]; norm_num)
  · simp [sigmaEx, trace, Fin.sum_univ_two]
    norm_num

/-- The example's two states do not commute. -/
lemma noncomm_ne : ketbra ket0 * sigmaEx ≠ sigmaEx * ketbra ket0 := by
  rw [ketbra_ket0]
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [sigmaEx, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- A non-commuting pair: `F(|0⟩⟨0|, σ) = √(3/4)`, by NC (9.60). -/
lemma fidelity_noncomm : fidelity (ketbra ket0) sigmaEx = √(3 / 4) := by
  rw [fidelity_comm (posSemidef_ketbra _) isDensity_sigmaEx.1, fidelity_ketbra isDensity_sigmaEx.1]
  congr 1
  simp [ket0, sigmaEx, dotProduct, mulVec, Fin.sum_univ_two]

/-- In this example `√ρ σ √ρ` is singular: `ρ` has rank 1, and `√ρ = ρ`. -/
lemma singular_noncomm :
    (cfc Real.sqrt (ketbra ket0) * sigmaEx * cfc Real.sqrt (ketbra ket0)).det = 0 := by
  have h : cfc Real.sqrt (ketbra ket0) = ketbra ket0 := by
    refine sqrt_eq_of_mul_self (posSemidef_ketbra _) ?_
    rw [ketbra_ket0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h, ketbra_ket0, det_fin_two]
  simp [sigmaEx, Matrix.mul_apply, Fin.sum_univ_two]

/-- The commuting case, NC (9.57): `F(diag r, diag s) = ∑_i √(r_i s_i)` for nonnegative `r, s`. -/
theorem fidelity_diagonal {r s : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i) :
    fidelity (diagonal fun i => (r i : ℂ)) (diagonal fun i => (s i : ℂ)) = ∑ i, √(r i * s i) := by
  have hroot : ∀ {a : ι → ℝ}, (∀ i, 0 ≤ a i) →
      cfc Real.sqrt (diagonal fun i => (a i : ℂ)) = diagonal fun i => (√(a i) : ℂ) := by
    intro a ha
    refine sqrt_eq_of_mul_self ?_ ?_
    · refine posSemidef_diagonal_iff.2 fun i => ?_
      rw [Complex.zero_le_real]
      exact Real.sqrt_nonneg _
    · rw [diagonal_mul_diagonal]
      congr 1
      funext i
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha i)]
  have hpsd : (diagonal fun i => ((√(r i * s i) : ℝ) : ℂ)).PosSemidef := by
    refine posSemidef_diagonal_iff.2 fun i => ?_
    rw [Complex.zero_le_real]
    exact Real.sqrt_nonneg _
  rw [fidelity, hroot hr, hroot hs, diagonal_mul_diagonal]
  have heq : (fun i => ((√(r i) : ℝ) : ℂ) * ((√(s i) : ℝ) : ℂ)) =
      fun i => ((√(r i * s i) : ℝ) : ℂ) := by
    funext i
    rw [← Complex.ofReal_mul, Real.sqrt_mul (hr i)]
  rw [heq, traceNorm_of_posSemidef hpsd, trace_diagonal, Complex.re_sum]
  simp

end Examples

section MaxMixed

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The maximally mixed state `I/d`. -/
def maxMixed (ι : Type) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ :=
  (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • 1

lemma isDensity_maxMixed : IsDensity (maxMixed ι) := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨PosSemidef.one.smul ?_, ?_⟩
  · rw [Complex.zero_le_real]
    positivity
  · rw [maxMixed, trace_smul, trace_one, smul_eq_mul]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hd)

/-- `F(I/d, I/d) = 1`. -/
lemma fidelity_maxMixed_self : fidelity (maxMixed ι) (maxMixed ι) = 1 :=
  (fidelity_eq_one_iff isDensity_maxMixed isDensity_maxMixed).2 rfl

/-- `F(I/d, vv*) = 1/√d` for a unit vector `v`, by TQI (3.80). -/
lemma fidelity_maxMixed_ketbra {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    fidelity (maxMixed ι) (ketbra v) = √((Fintype.card ι : ℝ)⁻¹) := by
  rw [fidelity_ketbra isDensity_maxMixed.1, dotProduct_mulVec_eq_trace, maxMixed,
    Matrix.smul_mul, Matrix.one_mul, trace_smul, trace_ketbra, hv]
  simp

end MaxMixed

section Edge

/-- Dimension 1: every density operator is `1`, and the fidelity of any two of them is `1`. -/
lemma fidelity_dim_one {ρ σ : Matrix (Fin 1) (Fin 1) ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    fidelity ρ σ = 1 := by
  have h : ρ = σ := by
    ext i j
    fin_cases i
    fin_cases j
    have h1 := hρ.2
    have h2 := hσ.2
    simp only [trace, Fin.sum_univ_one, diag_apply] at h1 h2
    simp [h1, h2]
  exact (fidelity_eq_one_iff hρ hσ).2 h

/-- The empty index has no density operator. -/
lemma not_isDensity_empty (ρ : Matrix Empty Empty ℂ) : ¬ IsDensity ρ := by
  rintro ⟨-, h⟩
  simp [trace] at h

/-- On the empty index the fidelity is `0`. -/
lemma fidelity_empty (P Q : Matrix Empty Empty ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    fidelity P Q = 0 :=
  (fidelity_eq_zero_iff hP hQ).2 (Subsingleton.elim _ _)

end Edge

/-- `|+⟩`. -/
def ketPlus : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![((√2)⁻¹ : ℝ), ((√2)⁻¹ : ℝ)]

/-- A non-commuting pure pair: `F(|0⟩⟨0|, |+⟩⟨+|) = 1/√2`, by TQI (3.81). -/
lemma fidelity_zero_plus : fidelity (ketbra ket0) (ketbra ketPlus) = (√2)⁻¹ := by
  rw [fidelity_ketbra_ketbra, ket0, EuclideanSpace.inner_single_left]
  simp [ketPlus]

end

end QCertBench.FIDELITY
