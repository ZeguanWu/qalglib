import QCertBench.GENTLEMEAS.Statement
import QCertBench.DENSITY.Basic
import QCertBench.FIDELITY.Basic

/-!
# GENTLEMEAS: sanity checks

Not part of the proof. These show that the hypotheses of the claims can hold together, check the
definitions on simple cases, and refute the printed remark after Lemma 8 for its first inequality:

* `unit_exists`: unit vectors exist in every nonempty `ℂ^ι`, so `Lemma7`, `Lemma8` and `Lemma8Sub` have
  instances (`ketbra u` is a state, `isDensity_ketbra`).
* `id_example`: `X = 1` satisfies `Lemma9`'s hypotheses with `λ = 0` for every state, and then
  `√X ρ √X = ρ`, so the disturbance is `0`.
* `proj_example`: a pure `ρ = |u⟩⟨u|` with the projector `X = |u⟩⟨u|` satisfies the hypotheses with
  `λ = 0`, `√X = X`, and `√X ρ √X = ρ`.
* `orth_example`: on `ℂ²`, `ρ = |0⟩⟨0|` with the orthogonal projector `X = |1⟩⟨1|` satisfies the
  hypotheses with `λ = 1`; then `√X ρ √X = 0` and `‖ρ − √X ρ √X‖₁ = 1 ≤ √8`.
* `remark_false` (issue GM-2): the remark "the inequalities of this lemma still hold if only
  `∑_j q_j ≤ 1`" fails for `D ≥ 1 − F`: with `σ = 0` (`∑_j q_j = 0`), `1 − F = 1 > ½ = D`.
-/

namespace QCertBench.GENTLEMEAS.Sanity

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST QCertBench.FIDELITY QCertBench.GENTLEMEAS
open scoped ComplexOrder

/-- Unit vectors exist in every nonempty `ℂ^ι`. -/
theorem unit_exists {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 ∧ IsDensity (ketbra (EuclideanSpace.single i (1 : ℂ))) := by
  have h : ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 := by simp
  exact ⟨h, isDensity_ketbra h⟩

/-- `|u⟩⟨u| |u⟩⟨u| = |u⟩⟨u|` for a unit vector `u`. -/
lemma ketbra_mul_self {ι : Type} [Fintype ι] {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) :
    ketbra u * ketbra u = ketbra u := by
  rw [ketbra_eq_vecMulVec, vecMulVec_mul_vecMulVec]
  have h : star (WithLp.ofLp u) ⬝ᵥ WithLp.ofLp u = 1 := by
    have h1 : (inner ℂ u u : ℂ) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hu]
      simp
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    first
      | exact h1
      | (rw [dotProduct_comm]; exact h1)
  rw [h, one_smul]

/-- A projector `|u⟩⟨u|` is its own square root. -/
lemma sqrt_ketbra {ι : Type} [Fintype ι] [DecidableEq ι] {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) :
    cfc Real.sqrt (ketbra u) = ketbra u :=
  sqrt_eq_of_mul_self (posSemidef_ketbra u) (ketbra_mul_self hu)

/-- `1 − |u⟩⟨u|` is positive semidefinite for a unit vector `u`. -/
lemma posSemidef_one_sub_ketbra {ι : Type} [Fintype ι] [DecidableEq ι] {u : EuclideanSpace ℂ ι}
    (hu : ‖u‖ = 1) : (1 - ketbra u).PosSemidef := by
  have hH : (1 - ketbra u)ᴴ = 1 - ketbra u := by
    rw [conjTranspose_sub, conjTranspose_one, (posSemidef_ketbra u).isHermitian.eq]
  have hsq : (1 - ketbra u)ᴴ * (1 - ketbra u) = 1 - ketbra u := by
    rw [hH, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      ketbra_mul_self hu]
    abel
  rw [← hsq]
  exact posSemidef_conjTranspose_mul_self _

/-- **`X = 1`**: `λ = 0` and no disturbance. -/
theorem id_example {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ} (hρ : IsDensity ρ) :
    (1 : Matrix ι ι ℂ).PosSemidef ∧ (1 - (1 : Matrix ι ι ℂ)).PosSemidef ∧
      1 - (trace (ρ * 1)).re ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧
      ρ - cfc Real.sqrt (1 : Matrix ι ι ℂ) * ρ * cfc Real.sqrt 1 = 0 := by
  have hs : cfc Real.sqrt (1 : Matrix ι ι ℂ) = 1 :=
    sqrt_eq_of_mul_self PosSemidef.one (Matrix.one_mul 1)
  refine ⟨PosSemidef.one, by rw [sub_self]; exact PosSemidef.zero, ?_, zero_le_one, ?_⟩
  · rw [Matrix.mul_one, hρ.2]
    simp
  · rw [hs, Matrix.one_mul, Matrix.mul_one, sub_self]

/-- **A pure `ρ` with the projector `X = ρ`**: `λ = 0` and no disturbance. -/
theorem proj_example {ι : Type} [Fintype ι] [DecidableEq ι] {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) :
    IsDensity (ketbra u) ∧ (ketbra u).PosSemidef ∧ (1 - ketbra u).PosSemidef ∧
      1 - (trace (ketbra u * ketbra u)).re ≤ 0 ∧
      ketbra u - cfc Real.sqrt (ketbra u) * ketbra u * cfc Real.sqrt (ketbra u) = 0 := by
  refine ⟨isDensity_ketbra hu, posSemidef_ketbra u, posSemidef_one_sub_ketbra hu, ?_, ?_⟩
  · rw [ketbra_mul_self hu, (isDensity_ketbra hu).2]
    simp
  · rw [sqrt_ketbra hu, ketbra_mul_self hu, ketbra_mul_self hu, sub_self]

/-- **An orthogonal projector on `ℂ²`**: `ρ = |0⟩⟨0|`, `X = |1⟩⟨1|`, so `λ = 1`, `√X ρ √X = 0` and the
disturbance `‖ρ‖₁ = 1` is within `√8`. -/
theorem orth_example :
    let u : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let v : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    IsDensity (ketbra u) ∧ (ketbra v).PosSemidef ∧ (1 - ketbra v).PosSemidef ∧
      1 - (trace (ketbra u * ketbra v)).re ≤ 1 ∧
      cfc Real.sqrt (ketbra v) * ketbra u * cfc Real.sqrt (ketbra v) = 0 ∧
      traceNorm (ketbra u - cfc Real.sqrt (ketbra v) * ketbra u * cfc Real.sqrt (ketbra v)) = 1 ∧
      (1 : ℝ) ≤ Real.sqrt (8 * 1) := by
  intro u v
  have hu : ‖u‖ = 1 := by simp [u]
  have hv : ‖v‖ = 1 := by simp [v]
  have hvu : ketbra v * ketbra u = 0 := by
    rw [ketbra_eq_vecMulVec, ketbra_eq_vecMulVec, vecMulVec_mul_vecMulVec]
    have : star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp u = 0 := by
      simp [u, v, dotProduct, Fin.sum_univ_two]
    rw [this, zero_smul]
    ext i j
    simp [vecMulVec]
  have hzero : cfc Real.sqrt (ketbra v) * ketbra u * cfc Real.sqrt (ketbra v) = 0 := by
    rw [sqrt_ketbra hv, hvu, Matrix.zero_mul]
  have htr : 0 ≤ (trace (ketbra u * ketbra v)).re := by
    rw [trace_mul_comm, hvu]
    simp
  refine ⟨isDensity_ketbra hu, posSemidef_ketbra v, posSemidef_one_sub_ketbra hv, by linarith,
    hzero, ?_, ?_⟩
  · rw [hzero, sub_zero, traceNorm_of_posSemidef (posSemidef_ketbra u), (isDensity_ketbra hu).2]
    simp
  · rw [show (8 : ℝ) * 1 = 8 by norm_num, Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num

/-- **The printed remark fails for `D ≥ 1 − F`** (issue GM-2): with `σ = 0`, a subnormalized "state"
with `∑_j q_j = 0 ≤ 1`, `1 − F(ρ, σ) = 1` while `D(ρ, σ) = ½`. -/
theorem remark_false {ι : Type} [Fintype ι] [DecidableEq ι] {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) :
    traceDist (ketbra u) 0 < 1 - winterF (ketbra u) 0 := by
  have hD : traceDist (ketbra u) 0 = 1 / 2 := by
    rw [traceDist, sub_zero, traceNorm_of_posSemidef (posSemidef_ketbra u), (isDensity_ketbra hu).2]
    simp
  rw [hD, winterF, Matrix.mul_zero, trace_zero]
  norm_num

end QCertBench.GENTLEMEAS.Sanity
