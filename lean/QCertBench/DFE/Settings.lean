import QCertBench.DFE.Moments

/-!
# DFE: the settings stage and Chebyshev's inequality (FL11 (5))

Under `settingsLaw ρ ℓ` (the product of `ℓ` copies of `kLaw ρ`) the coordinates are independent and
each has the law `kLaw ρ`. Hence `E Y = tr(ρσ)` and `Var Y = (1/ℓ²) ∑ᵢ Var Xᵢ ≤ 1/ℓ`, and
Chebyshev's inequality gives `Pr[|Y − tr(ρσ)| ≥ ε] ≤ 1/(ℓε²)`, which is `≤ δ` for
`ℓ = ⌈1/(ε²δ)⌉`.
-/

namespace QCertBench.DFE

open Matrix MeasureTheory ProbabilityTheory QCertBench.CIRCUIT QCertBench.PAULI
  QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

theorem settingsLaw_isProb {ψ : State n} (hψ : ‖ψ‖ = 1) (ℓ : ℕ) :
    IsProbabilityMeasure (settingsLaw (ketbra ψ) ℓ) := by
  haveI := kLaw_isProbabilityMeasure hψ
  unfold settingsLaw; infer_instance

/-- Each coordinate of the settings has the law `kLaw ρ`. -/
theorem integral_settings_coord {ψ : State n} (hψ : ‖ψ‖ = 1) {ℓ : ℕ} (i : Fin ℓ)
    (f : PauliIndex n → ℝ) :
    ∫ ks, f (ks i) ∂(settingsLaw (ketbra ψ) ℓ) = ∫ k, f k ∂(kLaw (ketbra ψ)) := by
  haveI := kLaw_isProbabilityMeasure hψ
  rw [settingsLaw]
  exact integral_comp_eval (measurable_of_countable f).aestronglyMeasurable

/-- The coordinates of the settings are independent. -/
theorem settings_iIndep {ψ : State n} (hψ : ‖ψ‖ = 1) {ℓ : ℕ} (f : PauliIndex n → ℝ) :
    iIndepFun (fun (i : Fin ℓ) (ks : Fin ℓ → PauliIndex n) => f (ks i))
      (settingsLaw (ketbra ψ) ℓ) := by
  haveI := kLaw_isProbabilityMeasure hψ
  rw [settingsLaw]
  exact iIndepFun_pi (X := fun _ => f) fun _ => (measurable_of_countable f).aemeasurable

/-- `E Y = tr(ρσ)`. -/
theorem integral_estY {ψ : State n} (hψ : ‖ψ‖ = 1) {σ : Op n} (hσ : σ.IsHermitian) {ℓ : ℕ}
    (hℓ : 0 < ℓ) :
    ∫ ks, estY (ketbra ψ) σ ks ∂(settingsLaw (ketbra ψ) ℓ) = (ketbra ψ * σ).trace.re := by
  haveI := settingsLaw_isProb hψ ℓ
  simp only [estY]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => Integrable.of_finite]
  have hc : ∀ i : Fin ℓ, ∫ ks, estX (ketbra ψ) σ (ks i) ∂(settingsLaw (ketbra ψ) ℓ) =
      (ketbra ψ * σ).trace.re := fun i =>
    (integral_settings_coord hψ i _).trans (integral_estX hψ hσ)
  rw [Finset.sum_congr rfl fun i _ => hc i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    one_div_mul_cancel (Nat.cast_ne_zero.2 hℓ.ne'), one_mul]

/-- `Var Y ≤ 1/ℓ`. -/
theorem variance_estY_le {ψ : State n} (hψ : ‖ψ‖ = 1) {σ : Op n} (hσ : IsDensity σ) {ℓ : ℕ}
    (hℓ : 0 < ℓ) : variance (estY (ketbra ψ) σ) (settingsLaw (ketbra ψ) ℓ) ≤ 1 / ℓ := by
  haveI := kLaw_isProbabilityMeasure hψ
  haveI := settingsLaw_isProb hψ ℓ
  set Z : Fin ℓ → (Fin ℓ → PauliIndex n) → ℝ := fun i ks => estX (ketbra ψ) σ (ks i) with hZ
  have hY : estY (ketbra ψ) σ = fun ks => (1 / ℓ : ℝ) * (∑ i, Z i) ks := by
    funext ks; simp only [estY, Z, Finset.sum_apply]
  have hind : iIndepFun Z (settingsLaw (ketbra ψ) ℓ) := settings_iIndep hψ (estX (ketbra ψ) σ)
  have hvar : variance (∑ i, Z i) (settingsLaw (ketbra ψ) ℓ) =
      ∑ i, variance (Z i) (settingsLaw (ketbra ψ) ℓ) :=
    IndepFun.variance_sum (fun i _ => MemLp.of_discrete) fun i _ j _ hij => hind.indepFun hij
  have hZi : ∀ i, variance (Z i) (settingsLaw (ketbra ψ) ℓ) ≤ 1 := fun i =>
    (variance_le_expectation_sq (measurable_of_countable _).aestronglyMeasurable).trans
      ((integral_settings_coord hψ i fun k => estX (ketbra ψ) σ k ^ 2).trans_le
        (integral_estX_sq_le hσ))
  rw [hY, variance_const_mul, hvar]
  calc (1 / ℓ : ℝ) ^ 2 * ∑ i, variance (Z i) (settingsLaw (ketbra ψ) ℓ)
      ≤ (1 / ℓ) ^ 2 * ∑ _i : Fin ℓ, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hZi i) (sq_nonneg _)
    _ = 1 / ℓ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
        field_simp

/-- Chebyshev: `Pr[|Y − tr(ρσ)| ≥ ε] ≤ 1/(ℓε²)`. -/
theorem settings_chebyshev {ψ : State n} (hψ : ‖ψ‖ = 1) {σ : Op n} (hσ : IsDensity σ) {ε : ℝ}
    (hε : 0 < ε) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (settingsLaw (ketbra ψ) ℓ).real
        {ks | ε ≤ |estY (ketbra ψ) σ ks - (ketbra ψ * σ).trace.re|} ≤ 1 / (ℓ * ε ^ 2) := by
  haveI := settingsLaw_isProb hψ ℓ
  have h := meas_ge_le_variance_div_sq (μ := settingsLaw (ketbra ψ) ℓ)
    (X := estY (ketbra ψ) σ) MemLp.of_discrete hε
  rw [integral_estY hψ hσ.1.isHermitian hℓ] at h
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (ENNReal.ofReal_le_ofReal ?_))
  calc variance (estY (ketbra ψ) σ) (settingsLaw (ketbra ψ) ℓ) / ε ^ 2 ≤ (1 / ℓ) / ε ^ 2 := by
        gcongr; exact variance_estY_le hψ hσ hℓ
    _ = 1 / (ℓ * ε ^ 2) := by rw [div_div]

theorem numSettings_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : 0 < numSettings ε δ :=
  Nat.ceil_pos.2 (by positivity)

/-- **FL11 (5).** -/
theorem eq5 : Eq5 := by
  intro n ψ σ ε δ hψ hσ hε hδ _
  have hℓ := numSettings_pos hε hδ
  refine (settings_chebyshev hψ hσ hε hℓ).trans ?_
  have hceil : 1 / (ε ^ 2 * δ) ≤ (numSettings ε δ : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ (numSettings ε δ : ℝ) * (ε ^ 2 * δ) := (div_le_iff₀ (by positivity)).1 hceil
  rw [div_le_iff₀ (mul_pos (Nat.cast_pos.2 hℓ) (pow_pos hε 2))]
  calc (1 : ℝ) ≤ (numSettings ε δ : ℝ) * (ε ^ 2 * δ) := h1
    _ = δ * (numSettings ε δ * ε ^ 2) := by ring

end

end QCertBench.DFE
