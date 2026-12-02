import QCertBench.DFE.Outcomes

/-!
# DFE: well-conditioned states (FL11 p. 2)

If every `tr(ρW_k)` is `0` or has modulus `≥ α`, then where `Pr(k) > 0`, `√d |χ_ρ(k)| ≥ α`, so
* `|X| = |χ_σ(k)|/|χ_ρ(k)| ≤ (1/√d)/|χ_ρ(k)| ≤ 1/α`;
* `mᵢ < 2 log(2/δ)/(d χ_ρ(kᵢ)² ℓ ε²) + 1 ≤ 2 log(2/δ)/(α² ℓ ε²) + 1`, and summing,
  `m ≤ ℓ + 2 log(2/δ)/(α² ε²)`;
* `|X| ≤ 1/α` everywhere (`X = 0` where `χ_ρ(k) = 0`), so Hoeffding's inequality for the `ℓ`
  independent `Xᵢ` gives `Pr[|Y − tr(ρσ)| ≥ ε] ≤ 2 exp(−ℓ ε² α²/2) ≤ δ` once
  `ℓ ≥ 2 log(2/δ)/(α²ε²)`.
-/

namespace QCertBench.DFE

open Matrix MeasureTheory ProbabilityTheory QCertBench.CIRCUIT QCertBench.PAULI
  QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

/-- For Hermitian `ρ`, `tr(ρW_k) = √d χ_ρ(k)` (a real number). -/
theorem trace_eq_sqrt_mul_chiR {ρ : Op n} (hρ : ρ.IsHermitian) (k : PauliIndex n) :
    (ρ * pauliString k).trace = ((Real.sqrt (dim n) * chiR ρ k : ℝ) : ℂ) := by
  have h := chi_eq_chiR hρ k
  have hs : (Real.sqrt (2 ^ n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sqrt_dim_pos n).ne'
  rw [chi, div_eq_iff hs] at h
  rw [h]; push_cast; ring

theorem sqrt_mul_abs_chiR_ge {ρ : Op n} (hρ : ρ.IsHermitian) {α : ℝ}
    (hw : IsWellConditioned ρ α) {k : PauliIndex n} (hk : chiR ρ k ≠ 0) :
    α ≤ Real.sqrt (dim n) * |chiR ρ k| := by
  have htr := trace_eq_sqrt_mul_chiR hρ k
  rcases hw k with h0 | hα
  · exfalso
    rw [htr, Complex.ofReal_eq_zero] at h0
    exact hk ((mul_eq_zero.1 h0).resolve_left (sqrt_dim_pos n).ne')
  · rw [htr, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (sqrt_dim_pos n)] at hα
    exact hα

theorem chiR_ne_zero_of_samplingProb {ρ : Op n} {k : PauliIndex n} (h : samplingProb ρ k ≠ 0) :
    chiR ρ k ≠ 0 := fun hk => h (by simp [samplingProb, hk])

/-- `|X| ≤ 1/α` for every `k` (`X = 0` where `χ_ρ(k) = 0`). -/
theorem abs_estX_le {ψ : State n} (hψ : ‖ψ‖ = 1) {σ : Op n} (hσ : IsDensity σ) {α : ℝ}
    (hα : 0 < α) (hw : IsWellConditioned (ketbra ψ) α) (k : PauliIndex n) :
    |estX (ketbra ψ) σ k| ≤ 1 / α := by
  by_cases hk : chiR (ketbra ψ) k = 0
  · simp only [estX, hk, div_zero, abs_zero]; positivity
  have hge := sqrt_mul_abs_chiR_ge (herm_ketbra hψ) hw hk
  have hpos : 0 < |chiR (ketbra ψ) k| := abs_pos.2 hk
  rw [estX, abs_div]
  calc |chiR σ k| / |chiR (ketbra ψ) k| ≤ (1 / Real.sqrt (dim n)) / |chiR (ketbra ψ) k| :=
        div_le_div_of_nonneg_right (abs_chiR_le hσ k) hpos.le
    _ = 1 / (Real.sqrt (dim n) * |chiR (ketbra ψ) k|) := by rw [div_div]
    _ ≤ 1 / α := one_div_le_one_div_of_le hα hge

theorem copies_le_well {ψ : State n} (hψ : ‖ψ‖ = 1) {α : ℝ} (hα : 0 < α)
    (hw : IsWellConditioned (ketbra ψ) α) {ε δ : ℝ} {ℓ : ℕ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ < 1) (hℓ : 0 < ℓ) {k : PauliIndex n} (hk : chiR (ketbra ψ) k ≠ 0) :
    (copies (ketbra ψ) ℓ ε δ k : ℝ) ≤ 1 + 2 * Real.log (2 / δ) / (α ^ 2 * ℓ * ε ^ 2) := by
  have hL := log_two_div_pos hδ hδ1
  have hd : (0 : ℝ) < dim n := by positivity
  have hℓr : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  have hχ2 : 0 < chiR (ketbra ψ) k ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk))
  have hge := sqrt_mul_abs_chiR_ge (herm_ketbra hψ) hw hk
  have hαd : α ^ 2 ≤ dim n * chiR (ketbra ψ) k ^ 2 := by
    have := pow_le_pow_left₀ hα.le hge 2
    rwa [mul_pow, sq_abs, Real.sq_sqrt hd.le] at this
  have hceil : (copies (ketbra ψ) ℓ ε δ k : ℝ) <
      2 / (dim n * chiR (ketbra ψ) k ^ 2 * ℓ * ε ^ 2) * Real.log (2 / δ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hle : 2 / (dim n * chiR (ketbra ψ) k ^ 2 * ℓ * ε ^ 2) * Real.log (2 / δ) ≤
      2 * Real.log (2 / δ) / (α ^ 2 * ℓ * ε ^ 2) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hαd hℓr.le) (sq_nonneg _))
  linarith

/-- Hoeffding's inequality for the settings stage of a well-conditioned state. -/
theorem settings_hoeffding_well {ψ : State n} (hψ : ‖ψ‖ = 1) {σ : Op n} (hσ : IsDensity σ)
    {α : ℝ} (hα : 0 < α) (hw : IsWellConditioned (ketbra ψ) α) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hℓα : 2 * Real.log (2 / δ) / (α ^ 2 * ε ^ 2) ≤ ℓ) :
    (settingsLaw (ketbra ψ) ℓ).real
        {ks | ε ≤ |estY (ketbra ψ) σ ks - (ketbra ψ * σ).trace.re|} ≤ δ := by
  haveI := settingsLaw_isProb hψ ℓ
  have hℓr : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  have hL := log_two_div_pos hδ hδ1
  have hH := hoeffding_abs (settings_iIndep (ℓ := ℓ) hψ (estX (ketbra ψ) σ))
    (fun _ => measurable_of_countable _) (fun _ => (by positivity : (0 : ℝ) ≤ 1 / α))
    (fun i ks => abs_estX_le hψ hσ hα hw (ks i)) (mul_pos hℓr hε).le
  have hc : ∀ i : Fin ℓ, ∫ ks', estX (ketbra ψ) σ (ks' i) ∂(settingsLaw (ketbra ψ) ℓ) =
      (ketbra ψ * σ).trace.re := fun i =>
    (integral_settings_coord hψ i _).trans (integral_estX hψ hσ.1.isHermitian)
  have hset : {ks : Fin ℓ → PauliIndex n |
      ε ≤ |estY (ketbra ψ) σ ks - (ketbra ψ * σ).trace.re|} =
      {ks | ℓ * ε ≤ |∑ i, (estX (ketbra ψ) σ (ks i) -
        ∫ ks', estX (ketbra ψ) σ (ks' i) ∂(settingsLaw (ketbra ψ) ℓ))|} := by
    ext ks
    simp only [Set.mem_setOf_eq, hc]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hid : ∑ i, estX (ketbra ψ) σ (ks i) - ℓ * (ketbra ψ * σ).trace.re =
        ℓ * (estY (ketbra ψ) σ ks - (ketbra ψ * σ).trace.re) := by
      rw [estY, mul_sub, ← mul_assoc, mul_one_div_cancel hℓr.ne', one_mul]
    rw [hid, abs_mul, abs_of_pos hℓr]
    constructor
    · intro h; exact mul_le_mul_of_nonneg_left h hℓr.le
    · intro h; exact le_of_mul_le_mul_left h hℓr
  rw [hset]
  refine hH.trans (hoeffding_tail_le hδ hδ1 ?_ ?_)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; positivity
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have key : 2 * Real.log (2 / δ) ≤ ℓ * (α ^ 2 * ε ^ 2) :=
      (div_le_iff₀ (by positivity)).1 hℓα
    rw [div_pow, one_pow,
      show 2 * Real.log (2 / δ) * (ℓ * (1 / α ^ 2)) = 2 * Real.log (2 / δ) * ℓ / α ^ 2 by ring,
      div_le_iff₀ (pow_pos hα 2)]
    nlinarith [mul_le_mul_of_nonneg_right key hℓr.le]

/-- **FL11 p. 2: well-conditioned states.** -/
theorem wellConditioned : WellConditioned := by
  intro n ψ σ α hψ hσ hα hw
  refine ⟨fun k _ => abs_estX_le hψ hσ hα hw k, ?_, ?_⟩
  · intro ε δ ℓ hε hδ hδ1 hℓ
    refine ⟨fun k hk => copies_le_well hψ hα hw hε hδ hδ1 hℓ
      (chiR_ne_zero_of_samplingProb hk), ?_⟩
    intro ks hks
    have hℓr : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
    simp only [totalCopies, Nat.cast_sum]
    calc ∑ i, (copies (ketbra ψ) ℓ ε δ (ks i) : ℝ)
        ≤ ∑ _i : Fin ℓ, (1 + 2 * Real.log (2 / δ) / (α ^ 2 * ℓ * ε ^ 2)) :=
          Finset.sum_le_sum fun i _ => copies_le_well hψ hα hw hε hδ hδ1 hℓ
            (chiR_ne_zero_of_samplingProb (hks i))
      _ = ℓ + 2 * Real.log (2 / δ) / (α ^ 2 * ε ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have := hℓr.ne'; have := hα.ne'; have := hε.ne'
          first | (field_simp; ring) | field_simp
  · intro ε δ hε hδ hδ1
    have hL := log_two_div_pos hδ hδ1
    have hpos : 0 < 2 * Real.log (2 / δ) / (α ^ 2 * ε ^ 2) := by positivity
    exact settings_hoeffding_well hψ hσ hα hw hε hδ hδ1 (Nat.ceil_pos.2 hpos) (Nat.le_ceil _)

end

end QCertBench.DFE
