import QCertBench.DFE.Basic

/-!
# DFE: the first two moments of `X` (FL11 (4), (12)–(14))

* `Pr(k) X(k) = χ_ρ(k) χ_σ(k)`, so `E X = ∑_k χ_ρ(k) χ_σ(k) = tr(ρσ)` by FL11 (2).
* `Pr(k) X(k)² = χ_σ(k)²` where `χ_ρ(k) ≠ 0` and `0` elsewhere, so
  `E X² ≤ ∑_k χ_σ(k)² = tr(σ²) ≤ 1`; and `Var X ≤ E X² ≤ 1`.
  (FL11 (13) writes `E X² = ∑_k χ_σ(k)²`, which holds exactly when `χ_σ(k) = 0` wherever `χ_ρ(k) = 0`, for example
  when every `χ_ρ(k) ≠ 0` or when `σ = ρ`; in general only `≤` holds; reading R8. Comment corrected 2026-11-10 after
  Astra's note N1.)
-/

namespace QCertBench.DFE

open Matrix MeasureTheory ProbabilityTheory QCertBench.CIRCUIT QCertBench.PAULI
  QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

theorem samplingProb_mul_estX (ρ σ : Op n) (k : PauliIndex n) :
    samplingProb ρ k * estX ρ σ k = chiR ρ k * chiR σ k := by
  unfold samplingProb estX
  by_cases h : chiR ρ k = 0
  · simp [h]
  · calc chiR ρ k ^ 2 * (chiR σ k / chiR ρ k)
        = chiR ρ k * (chiR σ k / chiR ρ k * chiR ρ k) := by ring
      _ = chiR ρ k * chiR σ k := by rw [div_mul_cancel₀ _ h]

theorem samplingProb_mul_estX_sq (ρ σ : Op n) (k : PauliIndex n) :
    samplingProb ρ k * estX ρ σ k ^ 2 = if chiR ρ k = 0 then 0 else chiR σ k ^ 2 := by
  unfold samplingProb estX
  split_ifs with h
  · simp [h]
  · rw [div_pow, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero 2 h)]

theorem herm_ketbra {ψ : State n} (hψ : ‖ψ‖ = 1) : (ketbra ψ).IsHermitian :=
  (isDensity_ketbra hψ).1.isHermitian

/-- `E X = tr(ρσ)`. -/
theorem integral_estX {ψ : State n} (hψ : ‖ψ‖ = 1) {σ : Op n} (hσ : σ.IsHermitian) :
    ∫ k, estX (ketbra ψ) σ k ∂(kLaw (ketbra ψ)) = (ketbra ψ * σ).trace.re := by
  rw [integral_kLaw, eq2 n _ σ (herm_ketbra hψ) hσ]
  exact Finset.sum_congr rfl fun k _ => samplingProb_mul_estX _ _ k

/-- **FL11 (4).** -/
theorem unbiased : Unbiased := fun _ _ _ hψ hσ => integral_estX hψ hσ.1.isHermitian

/-- `E X² ≤ 1`. -/
theorem integral_estX_sq_le {ψ : State n} {σ : Op n} (hσ : IsDensity σ) :
    ∫ k, estX (ketbra ψ) σ k ^ 2 ∂(kLaw (ketbra ψ)) ≤ 1 := by
  rw [integral_kLaw]
  calc ∑ k, samplingProb (ketbra ψ) k * estX (ketbra ψ) σ k ^ 2 ≤ ∑ k, chiR σ k ^ 2 :=
        Finset.sum_le_sum fun k _ => by
          rw [samplingProb_mul_estX_sq]
          split_ifs
          · exact sq_nonneg _
          · exact le_rfl
    _ ≤ 1 := sum_chiR_sq_le_one hσ

/-- `Var X ≤ 1`. -/
theorem variance_estX_le {ψ : State n} (hψ : ‖ψ‖ = 1) {σ : Op n} (hσ : IsDensity σ) :
    variance (estX (ketbra ψ) σ) (kLaw (ketbra ψ)) ≤ 1 := by
  haveI := kLaw_isProbabilityMeasure hψ
  exact (variance_le_expectation_sq (measurable_of_countable _).aestronglyMeasurable).trans
    (integral_estX_sq_le hσ)

/-- **FL11 (12)–(14).** -/
theorem secondMoment : SecondMoment := fun _ _ _ hψ hσ =>
  ⟨integral_estX_sq_le hσ, variance_estX_le hψ hσ⟩

end

end QCertBench.DFE
