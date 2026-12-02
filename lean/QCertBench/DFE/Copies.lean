import QCertBench.DFE.Outcomes

/-!
# DFE: the number of copies (FL11 (9), (10), Markov)

* `Pr(k) mₖ ≤ Pr(k) + 2 log(2/δ)/(d ℓ ε²)` for every `k` (from `⌈a⌉ < a + 1`), and there are
  `4ⁿ = d²` Pauli labels, so `E mᵢ ≤ 1 + (2d/(ℓε²)) log(2/δ)` (FL11 (9)).
* `E m = ℓ E mᵢ ≤ ℓ + (2d/ε²) log(2/δ)` and `ℓ < 1/(ε²δ) + 1` (FL11 (10)).
* `E mᵢ ≥ 1` (every `mᵢ ≥ 1` where `Pr(kᵢ) > 0`), so `E m ≥ ℓ > 0`, and Markov's inequality gives
  `Pr[m ≥ t E m] ≤ 1/t`.
-/

namespace QCertBench.DFE

open Matrix MeasureTheory ProbabilityTheory QCertBench.CIRCUIT QCertBench.PAULI
  QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

theorem card_pauliIndex : (Fintype.card (PauliIndex n) : ℝ) = dim n ^ 2 := by
  have h4 : Fintype.card (PauliIndex n) = 4 ^ n := by simp [PauliIndex]
  rw [h4]
  push_cast
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]

theorem samplingProb_mul_copies_le (ρ : Op n) {ℓ : ℕ} {ε δ : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (k : PauliIndex n) :
    samplingProb ρ k * (copies ρ ℓ ε δ k : ℝ) ≤
      samplingProb ρ k + 2 * Real.log (2 / δ) / (dim n * ℓ * ε ^ 2) := by
  have hL := log_two_div_pos hδ hδ1
  have hd : (0 : ℝ) < dim n := by positivity
  have hℓr : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  have hc : 0 ≤ 2 * Real.log (2 / δ) / (dim n * ℓ * ε ^ 2) := by positivity
  by_cases hk : chiR ρ k = 0
  · simp only [samplingProb, hk]; simpa using hc
  have hχ2 : 0 < chiR ρ k ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk))
  have hceil : (copies ρ ℓ ε δ k : ℝ) <
      2 / (dim n * chiR ρ k ^ 2 * ℓ * ε ^ 2) * Real.log (2 / δ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hid : chiR ρ k ^ 2 * (2 / (dim n * chiR ρ k ^ 2 * ℓ * ε ^ 2) * Real.log (2 / δ)) =
      2 * Real.log (2 / δ) / (dim n * ℓ * ε ^ 2) := by
    have := hd.ne'; have := hℓr.ne'; have := hε.ne'
    first | (field_simp; ring) | field_simp
  unfold samplingProb
  calc chiR ρ k ^ 2 * (copies ρ ℓ ε δ k : ℝ)
      ≤ chiR ρ k ^ 2 * (2 / (dim n * chiR ρ k ^ 2 * ℓ * ε ^ 2) * Real.log (2 / δ) + 1) :=
        mul_le_mul_of_nonneg_left hceil.le hχ2.le
    _ = chiR ρ k ^ 2 + 2 * Real.log (2 / δ) / (dim n * ℓ * ε ^ 2) := by rw [mul_add, hid]; ring

/-- `E mᵢ ≤ 1 + (2d/(ℓε²)) log(2/δ)`. -/
theorem integral_copies_le {ψ : State n} (hψ : ‖ψ‖ = 1) {ℓ : ℕ} {ε δ : ℝ} (hℓ : 0 < ℓ)
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∫ k, (copies (ketbra ψ) ℓ ε δ k : ℝ) ∂(kLaw (ketbra ψ)) ≤
      1 + 2 * dim n / (ℓ * ε ^ 2) * Real.log (2 / δ) := by
  rw [integral_kLaw]
  have hd : (0 : ℝ) < dim n := by positivity
  have hℓr : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  calc ∑ k, samplingProb (ketbra ψ) k * (copies (ketbra ψ) ℓ ε δ k : ℝ)
      ≤ ∑ k, (samplingProb (ketbra ψ) k + 2 * Real.log (2 / δ) / (dim n * ℓ * ε ^ 2)) :=
        Finset.sum_le_sum fun k _ => samplingProb_mul_copies_le _ hℓ hε hδ hδ1 k
    _ = 1 + 2 * dim n / (ℓ * ε ^ 2) * Real.log (2 / δ) := by
        rw [Finset.sum_add_distrib, sum_samplingProb hψ, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, card_pauliIndex]
        have := hd.ne'; have := hℓr.ne'; have := hε.ne'
        first | (field_simp; ring) | field_simp

/-- **FL11 (9).** -/
theorem eq9 : Eq9 := fun _ _ _ _ _ hψ hε hδ hδ1 hℓ => integral_copies_le hψ hℓ hε hδ hδ1

/-- `E mᵢ ≥ 1`. -/
theorem one_le_integral_copies {ψ : State n} (hψ : ‖ψ‖ = 1) {ℓ : ℕ} {ε δ : ℝ} (hℓ : 0 < ℓ)
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ ∫ k, (copies (ketbra ψ) ℓ ε δ k : ℝ) ∂(kLaw (ketbra ψ)) := by
  rw [integral_kLaw, ← sum_samplingProb hψ]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : chiR (ketbra ψ) k = 0
  · simp [samplingProb, hk]
  · have h1 : (1 : ℝ) ≤ copies (ketbra ψ) ℓ ε δ k :=
      Nat.one_le_cast.2 (copies_pos hℓ hε hδ hδ1 hk)
    calc samplingProb (ketbra ψ) k = samplingProb (ketbra ψ) k * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (samplingProb_nonneg _ k)

/-- `E m = ℓ E mᵢ`. -/
theorem integral_totalCopies {ψ : State n} (hψ : ‖ψ‖ = 1) (ℓ : ℕ) (ε δ : ℝ) :
    ∫ ks, (totalCopies (ketbra ψ) ε δ ks : ℝ) ∂(settingsLaw (ketbra ψ) ℓ) =
      ℓ * ∫ k, (copies (ketbra ψ) ℓ ε δ k : ℝ) ∂(kLaw (ketbra ψ)) := by
  haveI := settingsLaw_isProb hψ ℓ
  simp only [totalCopies, Nat.cast_sum]
  rw [integral_finsetSum _ fun i _ => Integrable.of_finite]
  rw [Finset.sum_congr rfl fun i _ =>
    integral_settings_coord hψ i fun k => (copies (ketbra ψ) ℓ ε δ k : ℝ)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **FL11 (10).** -/
theorem eq10 : Eq10 := by
  intro n ψ ε δ hψ hε hδ hδ1
  have hℓ := numSettings_pos hε hδ
  have hℓr : (0 : ℝ) < numSettings ε δ := Nat.cast_pos.2 hℓ
  rw [integral_totalCopies hψ]
  have h9 := integral_copies_le hψ hℓ hε hδ hδ1
  have hceil : (numSettings ε δ : ℝ) < 1 / (ε ^ 2 * δ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hL := log_two_div_pos hδ hδ1
  calc (numSettings ε δ : ℝ) * ∫ k, (copies (ketbra ψ) (numSettings ε δ) ε δ k : ℝ)
        ∂(kLaw (ketbra ψ))
      ≤ numSettings ε δ * (1 + 2 * dim n / (numSettings ε δ * ε ^ 2) * Real.log (2 / δ)) :=
        mul_le_mul_of_nonneg_left h9 hℓr.le
    _ = numSettings ε δ + 2 * dim n / ε ^ 2 * Real.log (2 / δ) := by
        have := hℓr.ne'; have := hε.ne'
        first | (field_simp; ring) | field_simp
    _ ≤ 1 + 1 / (ε ^ 2 * δ) + 2 * dim n / ε ^ 2 * Real.log (2 / δ) := by linarith

/-- **FL11 p. 2: Markov's inequality for the number of copies.** -/
theorem markov : Markov := by
  intro n ψ ε δ t hψ hε hδ hδ1 ht
  have hℓ := numSettings_pos hε hδ
  have hℓr : (1 : ℝ) ≤ numSettings ε δ := Nat.one_le_cast.2 hℓ
  haveI := settingsLaw_isProb hψ (numSettings ε δ)
  set E := ∫ ks, (totalCopies (ketbra ψ) ε δ ks : ℝ)
    ∂(settingsLaw (ketbra ψ) (numSettings ε δ)) with hE
  have hE1 : 1 ≤ E := by
    rw [hE, integral_totalCopies hψ]
    have := one_le_integral_copies hψ hℓ hε hδ hδ1
    nlinarith
  have h := mul_meas_ge_le_integral_of_nonneg (μ := settingsLaw (ketbra ψ) (numSettings ε δ))
    (f := fun ks => (totalCopies (ketbra ψ) ε δ ks : ℝ))
    (ae_of_all _ fun ks => Nat.cast_nonneg _) Integrable.of_finite (t * E)
  rw [← hE] at h
  have ht0 : 0 < t := by linarith
  rw [le_div_iff₀ ht0]
  have hEpos : 0 < E := by linarith
  refine le_of_mul_le_mul_right ?_ hEpos
  linarith

end

end QCertBench.DFE
