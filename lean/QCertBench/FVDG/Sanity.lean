import QCertBench.FVDG.Statement
import QCertBench.FIDELITY.Sanity
import QCertBench.TRACEDIST.Sanity

/-!
# FVDG: sanity checks

Written before the statement was frozen; nothing here uses this item's proof. Every value comes
from the accepted items TRACEDIST and FIDELITY.

1. **The hypotheses can hold together.** On every nonempty finite index there are density
   operators, in both arguments (`hyps_density`), and unit vectors (`hyps_pure`). The empty index
   has none (FIDELITY's `not_isDensity_empty`), so there the claims are vacuous, as in TQI, where
   `D(X)` is empty for `X = ℂ^∅`.
2. **The square roots have nonnegative arguments** where the theorem is about them:
   `1 − F(ρ, σ)² ≥ 0` for states (`one_sub_fidelity_sq_nonneg`, FIDELITY's `0 ≤ F ≤ 1`).
3. **The conventions.** `D(ρ, σ) = ½‖ρ − σ‖₁` by TRACEDIST's definition (`traceDist_eq`), so the
   block's form is TQI's (3.205) divided by `2` (issue TD-1).
4. **The values at the two required points** satisfy the claims, with equality on both sides:
   * `ρ = σ` (`equal_states`): `D = 0`, `‖ρ − σ‖₁ = 0`, `F = 1`;
   * two orthogonal pure states (`orthogonal_states`): `D = 1`, `‖ρ − σ‖₁ = 2`, `F = 0`.
5. **The claims are not equalities in general** (`mixed_example`): for `ρ = |0⟩⟨0|` and the
   maximally mixed `σ = I/2` on one qubit, `D = 1/2` and `F = 1/√2`, so
   `1 − F < D < √(1 − F²)`. Both inequalities are strict, and the equality of `PureStates` fails
   when only one state is pure (reading choice R5).
-/

namespace QCertBench.FVDG

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST QCertBench.FIDELITY
open scoped InnerProductSpace ComplexOrder

noncomputable section

section Hypotheses

variable (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The hypotheses of `TraceNormForm` and `Block` hold together on every nonempty finite index. -/
lemma hyps_density : ∃ ρ σ : Matrix ι ι ℂ, IsDensity ρ ∧ IsDensity σ :=
  FIDELITY.hyps_density ι

/-- The hypotheses of `PureStates` hold together on every nonempty finite index. -/
lemma hyps_pure : ∃ u v : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧ ‖v‖ = 1 :=
  let ⟨u, hu⟩ := FIDELITY.exists_unit ι
  ⟨u, u, hu, hu⟩

end Hypotheses

section Values

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `1 − F(ρ, σ)² ≥ 0` for states, so `√(1 − F²)` is the real square root of a nonnegative
number (FIDELITY's `0 ≤ F ≤ 1`). -/
lemma one_sub_fidelity_sq_nonneg {ρ σ : Matrix ι ι ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    0 ≤ 1 - fidelity ρ σ ^ 2 := by
  have h0 := fidelity_nonneg ρ σ
  have h1 := fidelity_le_one hρ hσ
  nlinarith

/-- The block's `D` is TQI's `½‖ρ − σ‖₁` (TRACEDIST's definition; issue TD-1). -/
lemma traceDist_eq (ρ σ : Matrix ι ι ℂ) : traceDist ρ σ = traceNorm (ρ - σ) / 2 :=
  rfl

/-- **`ρ = σ`**: `D = 0`, `‖ρ − σ‖₁ = 0` and `F = 1`. Both inequalities of `Block` and of
`TraceNormForm` hold with equality. -/
theorem equal_states {ρ : Matrix ι ι ℂ} (hρ : IsDensity ρ) :
    traceDist ρ ρ = 0 ∧ traceNorm (ρ - ρ) = 0 ∧ fidelity ρ ρ = 1 ∧
      (1 - fidelity ρ ρ = traceDist ρ ρ ∧ traceDist ρ ρ = √(1 - fidelity ρ ρ ^ 2)) ∧
      (1 - traceNorm (ρ - ρ) / 2 = fidelity ρ ρ ∧
        fidelity ρ ρ = √(1 - traceNorm (ρ - ρ) ^ 2 / 4)) ∧
      (2 - 2 * fidelity ρ ρ = traceNorm (ρ - ρ) ∧
        traceNorm (ρ - ρ) = 2 * √(1 - fidelity ρ ρ ^ 2)) := by
  have hN : traceNorm (ρ - ρ) = 0 := (traceNorm_eq_zero_iff _).2 (sub_self ρ)
  have hD : traceDist ρ ρ = 0 := by rw [traceDist_eq, hN, zero_div]
  have hF : fidelity ρ ρ = 1 := (fidelity_eq_one_iff hρ hρ).2 rfl
  refine ⟨hD, hN, hF, ?_, ?_, ?_⟩ <;> rw [hF] <;> (try rw [hD]) <;> (try rw [hN]) <;> norm_num

/-- **Two orthogonal pure states** `|i⟩⟨i|`, `|j⟩⟨j|` with `i ≠ j`: `D = 1`, `‖ρ − σ‖₁ = 2` and
`F = 0`. Both inequalities of `Block` and of `TraceNormForm` hold with equality. -/
theorem orthogonal_states {i j : ι} (hij : i ≠ j) :
    traceDist (ketbra (EuclideanSpace.single i (1 : ℂ))) (ketbra (EuclideanSpace.single j 1)) = 1 ∧
      traceNorm (ketbra (EuclideanSpace.single i (1 : ℂ)) - ketbra (EuclideanSpace.single j 1)) =
        2 ∧
      fidelity (ketbra (EuclideanSpace.single i (1 : ℂ))) (ketbra (EuclideanSpace.single j 1)) =
        0 ∧
      (1 - fidelity (ketbra (EuclideanSpace.single i (1 : ℂ))) (ketbra (EuclideanSpace.single j 1)) =
          traceDist (ketbra (EuclideanSpace.single i (1 : ℂ))) (ketbra (EuclideanSpace.single j 1)) ∧
        traceDist (ketbra (EuclideanSpace.single i (1 : ℂ))) (ketbra (EuclideanSpace.single j 1)) =
          √(1 - fidelity (ketbra (EuclideanSpace.single i (1 : ℂ)))
            (ketbra (EuclideanSpace.single j 1)) ^ 2)) := by
  have hD := TRACEDIST.traceDist_single (ι := ι) hij
  have hN : traceNorm (ketbra (EuclideanSpace.single i (1 : ℂ)) -
      ketbra (EuclideanSpace.single j 1)) = 2 := by
    have h := hD
    rw [traceDist_eq] at h
    linarith
  have hF := FIDELITY.fidelity_single_ne (ι := ι) hij
  refine ⟨hD, hN, hF, ?_⟩
  rw [hD, hF]
  norm_num

/-- `|0⟩` on one qubit, as `Fin 2`. -/
def e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1

/-- `|1⟩` on one qubit, as `Fin 2`. -/
def e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1

/-- `|0⟩⟨0| − I/2 = ½|0⟩⟨0| − ½|1⟩⟨1|`. -/
lemma ketbra_e0_sub_maxMixed :
    ketbra e0 - maxMixed (Fin 2) = ((1 / 2 : ℝ) : ℂ) • ketbra e0 - ((1 / 2 : ℝ) : ℂ) • ketbra e1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [ketbra_apply, maxMixed, e0, e1]
  norm_num

/-- **A mixed pair where both inequalities are strict**: `ρ = |0⟩⟨0|`, `σ = I/2`. Then
`D(ρ, σ) = 1/2` (TRACEDIST's TQI (1.184) with `α = β = ½` and orthogonal `|0⟩`, `|1⟩`) and
`F(ρ, σ) = 1/√2` (FIDELITY's TQI (3.80)), so `1 − F < D < √(1 − F²)`. In particular the
equality of `PureStates` fails when only one state is pure. -/
theorem mixed_example :
    IsDensity (ketbra e0) ∧ IsDensity (maxMixed (Fin 2)) ∧
      traceDist (ketbra e0) (maxMixed (Fin 2)) = 1 / 2 ∧
      fidelity (ketbra e0) (maxMixed (Fin 2)) = √(2⁻¹) ∧
      1 - fidelity (ketbra e0) (maxMixed (Fin 2)) < traceDist (ketbra e0) (maxMixed (Fin 2)) ∧
      traceDist (ketbra e0) (maxMixed (Fin 2)) <
        √(1 - fidelity (ketbra e0) (maxMixed (Fin 2)) ^ 2) := by
  have hu : ‖e0‖ = 1 := by simp [e0]
  have hv : ‖e1‖ = 1 := by simp [e1]
  have hρ : IsDensity (ketbra e0) := isDensity_ketbra hu
  have hσ : IsDensity (maxMixed (Fin 2)) := isDensity_maxMixed
  have horth : ⟪e0, e1⟫_ℂ = 0 := by
    rw [e0, e1, EuclideanSpace.inner_single_left]
    simp
  have hN : traceNorm (ketbra e0 - maxMixed (Fin 2)) = 1 := by
    rw [ketbra_e0_sub_maxMixed,
      (TRACEDIST.pureStates_claim (Fin 2) e0 e1 hu hv).1 (1 / 2) (1 / 2) (by norm_num)
        (by norm_num), horth]
    norm_num
  have hD : traceDist (ketbra e0) (maxMixed (Fin 2)) = 1 / 2 := by
    rw [traceDist_eq, hN]
  have hF : fidelity (ketbra e0) (maxMixed (Fin 2)) = √(2⁻¹) := by
    rw [fidelity_comm hρ.1 hσ.1, fidelity_maxMixed_ketbra hu]
    simp
  have hs : (1 / 2 : ℝ) < √(2⁻¹) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsq : √(2⁻¹ : ℝ) ^ 2 = 2⁻¹ := Real.sq_sqrt (by norm_num)
  refine ⟨hρ, hσ, hD, hF, ?_, ?_⟩
  · rw [hD, hF]
    linarith
  · rw [hD, hF, hsq, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num]
    exact hs

end Values

end

end QCertBench.FVDG
