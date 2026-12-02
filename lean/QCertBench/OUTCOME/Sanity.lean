import QCertBench.OUTCOME.Statement
import QCertBench.HELSTROM.Sanity
import QCertBench.TRACEDIST.Sanity
import QCertBench.ADVPOS.Sanity

/-!
# OUTCOME: sanity checks

Not part of the proof, and independent of it: nothing here uses `OUTCOME.Main`. It shows that the
hypotheses of `QCertBench.OUTCOME.Statement` can hold together on every nonempty finite index, and
that the claims are not trivial:
* `measurement_hyps`, `density_hyps`, `projector_hyps`, `pure_hyps`: density operators, unit
  vectors, measurements (the computational-basis measurement, `ADVPOS`'s `labelMeasurement id`),
  and operators `P` that are projectors and positive with `P ≤ I` exist, all at once;
* `outcomeProb_compBasis`, `tvDist_compBasis`: measuring `uu*` in the computational basis gives the
  probabilities `|u_i|²` of de Wolf's exercise, so the third part of `PureStates` is the
  computational-basis case of its second part (the Born rule; `HELSTROM`'s Sanity shows the same
  for CIRCUIT's `measProj`);
* **identical states** (`identical`): every measurement gives `D(p, p) = 0`, and `D(ρ, ρ) = 0`;
* **orthogonal pure states** (`orthogonal`): for `|i⟩, |j⟩` with `i ≠ j`, the computational basis
  gives `D(p, q) = 1 = D(ρ, σ)`, the largest value, while `‖|i⟩ − |j⟩‖ = √2`;
* **a qubit example** (`qubit`): for `|0⟩` and `|+⟩`, the computational basis gives `D(p, q) = ½`,
  strictly less than `D(ρ, σ) = 1/√2`, so not every measurement attains the trace distance and the
  existence part of `MeasurementBound` says something.
-/

namespace QCertBench.OUTCOME

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST QCertBench.HELSTROM QCertBench.ADVPOS
open scoped ComplexOrder

noncomputable section

section Hyps

variable (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
/-- The hypotheses of `MeasuredNorm` hold: the computational-basis measurement on `ℂ^ι` is a
(projective) measurement, with alphabet `ι`. -/
lemma measurement_hyps : IsMeasurement (labelMeasurement (id : ι → ι)) :=
  (isProjective_labelMeasurement id).1

/-- The hypotheses of `MeasurementBound` hold together. -/
lemma density_hyps : ∃ ρ σ : Matrix ι ι ℂ, IsDensity ρ ∧ IsDensity σ ∧
    IsMeasurement (labelMeasurement (id : ι → ι)) :=
  let ⟨ρ, hρ⟩ := exists_density (ι := ι)
  ⟨ρ, ρ, hρ, hρ, measurement_hyps ι⟩

/-- The hypotheses of `ProjectorFormula` hold together: `P = 1` is a projector and a positive
operator with `P ≤ I`. -/
lemma projector_hyps : ∃ ρ σ P : Matrix ι ι ℂ, IsDensity ρ ∧ IsDensity σ ∧ P.PosSemidef ∧
    (1 - P).PosSemidef ∧ P.IsHermitian ∧ P * P = P :=
  let ⟨ρ, hρ⟩ := exists_density (ι := ι)
  ⟨ρ, ρ, 1, hρ, hρ, PosSemidef.one, by simpa using PosSemidef.zero, isHermitian_one, mul_one 1⟩

/-- The hypotheses of `PureStates` hold together. -/
lemma pure_hyps : ∃ u v : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
    IsMeasurement (labelMeasurement (id : ι → ι)) :=
  let ⟨u, hu⟩ := exists_unit ι
  ⟨u, u, hu, hu, measurement_hyps ι⟩

end Hyps

section Examples

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The Born rule in the computational basis**: measuring `uu*` with `{|i⟩⟨i|}` gives outcome
`i` with probability `|u_i|²`. -/
lemma outcomeProb_compBasis (u : EuclideanSpace ℂ ι) (i : ι) :
    outcomeProb (labelMeasurement (id : ι → ι)) (ketbra u) i = ‖u i‖ ^ 2 := by
  rw [outcomeProb_labelMeasurement, Finset.sum_filter]
  simp

/-- de Wolf's distributions `|u_i|²` are the computational-basis outcome distributions. -/
lemma tvDist_compBasis (u v : EuclideanSpace ℂ ι) :
    tvDist (outcomeProb (labelMeasurement (id : ι → ι)) (ketbra u))
        (outcomeProb (labelMeasurement (id : ι → ι)) (ketbra v)) =
      tvDist (fun i => ‖u i‖ ^ 2) (fun i => ‖v i‖ ^ 2) := by
  simp only [tvDist, outcomeProb_compBasis]

/-- **Identical states**: every measurement gives `D(p, p) = 0`, and `D(ρ, ρ) = 0`. -/
lemma identical {α : Type} [Fintype α] (μ : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    tvDist (outcomeProb μ ρ) (outcomeProb μ ρ) = 0 ∧ traceDist ρ ρ = 0 := by
  refine ⟨by simp [tvDist], ?_⟩
  have h := traceNorm_real_smul 0 ρ
  simp only [Complex.ofReal_zero, zero_smul, abs_zero, zero_mul] at h
  rw [traceDist, sub_self, h, zero_div]

omit [Fintype ι] in
/-- `|δ_{ki} − δ_{kj}| = δ_{ki} + δ_{kj}` for `i ≠ j`. -/
private lemma abs_ite_sub_ite {i j k : ι} (hij : i ≠ j) :
    |(if k = i then (1 : ℝ) else 0) - (if k = j then 1 else 0)| =
      (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
  by_cases hi : k = i
  · subst hi
    simp [hij]
  · by_cases hj : k = j
    · subst hj
      simp [hi]
    · simp [hi, hj]

/-- **Orthogonal pure states** `|i⟩, |j⟩`, `i ≠ j`: the computational basis gives `D(p, q) = 1`,
which is `D(|i⟩⟨i|, |j⟩⟨j|)`, and `‖|i⟩ − |j⟩‖ = √2`. -/
lemma orthogonal {i j : ι} (hij : i ≠ j) :
    tvDist (outcomeProb (labelMeasurement (id : ι → ι)) (ketbra (EuclideanSpace.single i (1 : ℂ))))
        (outcomeProb (labelMeasurement (id : ι → ι)) (ketbra (EuclideanSpace.single j (1 : ℂ)))) =
      1 ∧
    traceDist (ketbra (EuclideanSpace.single i (1 : ℂ))) (ketbra (EuclideanSpace.single j 1)) = 1 ∧
    ‖EuclideanSpace.single i (1 : ℂ) - EuclideanSpace.single j 1‖ = √2 := by
  have hsq : ∀ k : ι, ‖(EuclideanSpace.single i (1 : ℂ)) k‖ ^ 2 = if k = i then 1 else 0 :=
    fun k => by by_cases h : k = i <;> simp [h]
  have hsq' : ∀ k : ι, ‖(EuclideanSpace.single j (1 : ℂ)) k‖ ^ 2 = if k = j then 1 else 0 :=
    fun k => by by_cases h : k = j <;> simp [h]
  refine ⟨?_, traceDist_single ι hij, ?_⟩
  · rw [tvDist_compBasis, tvDist]
    simp only [hsq, hsq', abs_ite_sub_ite hij, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    norm_num
  · rw [EuclideanSpace.norm_eq]
    congr 1
    have : ∀ k : ι,
        ‖(EuclideanSpace.single i (1 : ℂ) - EuclideanSpace.single j 1 : EuclideanSpace ℂ ι) k‖ ^ 2 =
          (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
      intro k
      by_cases hi : k = i
      · subst hi
        simp [hij]
      · by_cases hj : k = j
        · subst hj
          simp [hi]
        · simp [hi, hj]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num

/-- **A qubit example**, `|0⟩` and `|+⟩`: the computational basis gives `D(p, q) = ½`, strictly
less than `D(|0⟩⟨0|, |+⟩⟨+|) = 1/√2`. -/
lemma qubit :
    tvDist (outcomeProb (labelMeasurement (id : Fin 2 → Fin 2))
          (ketbra (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))))
        (outcomeProb (labelMeasurement (id : Fin 2 → Fin 2)) (ketbra plus)) = 1 / 2 ∧
    traceDist (ketbra (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))) (ketbra plus) = (√2)⁻¹ ∧
    (1 / 2 : ℝ) < (√2)⁻¹ := by
  have hp : ∀ k : Fin 2, ‖plus k‖ ^ 2 = 1 / 2 := by
    intro k
    fin_cases k <;>
      simp [plus, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  refine ⟨?_, traceDist_zero_plus, ?_⟩
  · rw [tvDist_compBasis, tvDist, Fin.sum_univ_two]
    simp only [hp]
    simp
    norm_num
  · rw [one_div, inv_lt_inv₀ (by norm_num) (by positivity)]
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num

end Examples

end

end QCertBench.OUTCOME
