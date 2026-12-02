import QCertBench.DFE.Outcomes

/-!
# DFE: the success probability (FL11 p. 2)

"With probability `≥ 1 − 2δ`, `tr(ρσ) ∈ [Ỹ − 2ε, Ỹ + 2ε]`": a union bound over the two stages.
For settings `ks` with every `χ_ρ(kᵢ) ≠ 0` and `|Y − tr(ρσ)| < ε`, FL11 (8) gives
`Pr_A[|Ỹ − tr(ρσ)| ≤ 2ε] ≥ 1 − δ`; settings with some `χ_ρ(kᵢ) = 0` have probability `0`, and
`|Y − tr(ρσ)| ≥ ε` has probability `≤ δ` by FL11 (5). Integrating over the settings gives
`≥ 1 − 2δ`.
-/

namespace QCertBench.DFE

open Matrix MeasureTheory ProbabilityTheory QCertBench.CIRCUIT QCertBench.PAULI
  QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

/-- Settings of probability zero: some `χ_ρ(kᵢ) = 0`. -/
theorem settings_zero_null {ψ : State n} (hψ : ‖ψ‖ = 1) (ℓ : ℕ) :
    settingsLaw (ketbra ψ) ℓ {ks | ∃ i, chiR (ketbra ψ) (ks i) = 0} = 0 := by
  haveI := kLaw_isProbabilityMeasure hψ
  have hU : {ks : Fin ℓ → PauliIndex n | ∃ i, chiR (ketbra ψ) (ks i) = 0} =
      ⋃ i, Function.eval i ⁻¹' {k | chiR (ketbra ψ) k = 0} := by
    ext ks; simp
  rw [hU, measure_iUnion_null_iff]
  intro i
  rw [settingsLaw]
  exact Measure.pi_eval_preimage_null (μ := fun _ => kLaw (ketbra ψ)) (kLaw_zero_set _)

/-- For good settings, the outcome stage succeeds with probability `≥ 1 − δ`; in general, the
conditional success probability is at least `1 − δ` minus the two bad-settings indicators. -/
theorem success_pointwise {ψ : State n} (hψ : ‖ψ‖ = 1) {σ : Op n} (hσ : IsDensity σ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) {ℓ : ℕ} (hℓ : 0 < ℓ) (ks : Fin ℓ → PauliIndex n) :
    (1 - δ) - {ks : Fin ℓ → PauliIndex n |
        ε ≤ |estY (ketbra ψ) σ ks - (ketbra ψ * σ).trace.re|}.indicator 1 ks
      - {ks : Fin ℓ → PauliIndex n | ∃ i, chiR (ketbra ψ) (ks i) = 0}.indicator 1 ks ≤
    (outcomesLaw (ketbra ψ) σ ε δ ks).real
      {A | |estYt (ketbra ψ) ε δ ks A - (ketbra ψ * σ).trace.re| ≤ 2 * ε} := by
  haveI := outcomesLaw_isProb hσ (ketbra ψ) ε δ ks
  have hg0 : 0 ≤ (outcomesLaw (ketbra ψ) σ ε δ ks).real
      {A | |estYt (ketbra ψ) ε δ ks A - (ketbra ψ * σ).trace.re| ≤ 2 * ε} := measureReal_nonneg
  have hi1 : (0 : ℝ) ≤ {ks : Fin ℓ → PauliIndex n |
      ε ≤ |estY (ketbra ψ) σ ks - (ketbra ψ * σ).trace.re|}.indicator 1 ks :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hi0 : (0 : ℝ) ≤ {ks : Fin ℓ → PauliIndex n | ∃ i, chiR (ketbra ψ) (ks i) = 0}.indicator 1 ks :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases h1 : ks ∈ {ks : Fin ℓ → PauliIndex n |
      ε ≤ |estY (ketbra ψ) σ ks - (ketbra ψ * σ).trace.re|}
  · have e1 : {ks : Fin ℓ → PauliIndex n |
      ε ≤ |estY (ketbra ψ) σ ks - (ketbra ψ * σ).trace.re|}.indicator 1 ks = (1 : ℝ) := by
      rw [Set.indicator_of_mem h1]; rfl
    linarith
  by_cases h0 : ks ∈ {ks : Fin ℓ → PauliIndex n | ∃ i, chiR (ketbra ψ) (ks i) = 0}
  · have e0 : {ks : Fin ℓ → PauliIndex n | ∃ i, chiR (ketbra ψ) (ks i) = 0}.indicator 1 ks = (1 : ℝ) := by
      rw [Set.indicator_of_mem h0]; rfl
    linarith
  rw [Set.indicator_apply, if_neg h1, Set.indicator_apply, if_neg h0, sub_zero, sub_zero]
  have hks : ∀ i, chiR (ketbra ψ) (ks i) ≠ 0 := fun i hi => h0 ⟨i, hi⟩
  have hY : |estY (ketbra ψ) σ ks - (ketbra ψ * σ).trace.re| < ε := lt_of_not_ge h1
  have h8 := eq8 n ψ σ ε δ ℓ ks hψ hσ hε hδ hδ1 hℓ hks
  have hcov : Set.univ ⊆
      {A | |estYt (ketbra ψ) ε δ ks A - (ketbra ψ * σ).trace.re| ≤ 2 * ε} ∪
        {A | ε ≤ |estYt (ketbra ψ) ε δ ks A - estY (ketbra ψ) σ ks|} := by
    intro A _
    by_cases hA : ε ≤ |estYt (ketbra ψ) ε δ ks A - estY (ketbra ψ) σ ks|
    · exact Or.inr hA
    · left
      have h2 := abs_lt.1 (lt_of_not_ge hA)
      have h3 := abs_lt.1 hY
      show |estYt (ketbra ψ) ε δ ks A - (ketbra ψ * σ).trace.re| ≤ 2 * ε
      rw [abs_le]; constructor <;> linarith
  have h := (measureReal_mono (μ := outcomesLaw (ketbra ψ) σ ε δ ks) hcov).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h
  linarith

/-- **FL11 p. 2: success probability `≥ 1 − 2δ`.** -/
theorem success : Success := by
  intro n ψ σ ε δ hψ hσ hε hδ hδ1
  have hℓ : 0 < numSettings ε δ := numSettings_pos hε hδ
  haveI := settingsLaw_isProb hψ (numSettings ε δ)
  have hB1 := eq5 n ψ σ ε δ hψ hσ hε hδ hδ1
  have hB0 : (settingsLaw (ketbra ψ) (numSettings ε δ)).real
      {ks | ∃ i, chiR (ketbra ψ) (ks i) = 0} = 0 := by
    rw [measureReal_def, settings_zero_null hψ, ENNReal.toReal_zero]
  have hint : ∫ ks, ((1 - δ) - {ks : Fin (numSettings ε δ) → PauliIndex n |
        ε ≤ |estY (ketbra ψ) σ ks - (ketbra ψ * σ).trace.re|}.indicator 1 ks
      - {ks : Fin (numSettings ε δ) → PauliIndex n |
        ∃ i, chiR (ketbra ψ) (ks i) = 0}.indicator 1 ks) ∂(settingsLaw (ketbra ψ) (numSettings ε δ)) =
      (1 - δ) - (settingsLaw (ketbra ψ) (numSettings ε δ)).real
          {ks | ε ≤ |estY (ketbra ψ) σ ks - (ketbra ψ * σ).trace.re|}
        - (settingsLaw (ketbra ψ) (numSettings ε δ)).real
          {ks | ∃ i, chiR (ketbra ψ) (ks i) = 0} := by
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
      one_smul, integral_indicator_one MeasurableSet.of_discrete,
      integral_indicator_one MeasurableSet.of_discrete]
  have hmono := integral_mono (μ := settingsLaw (ketbra ψ) (numSettings ε δ))
    Integrable.of_finite Integrable.of_finite
    (fun ks => success_pointwise hψ hσ hε hδ hδ1 hℓ ks)
  rw [hint] at hmono
  unfold successProb
  linarith

end

end QCertBench.DFE
