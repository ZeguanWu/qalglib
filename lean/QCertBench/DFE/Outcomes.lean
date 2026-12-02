import QCertBench.DFE.Settings
import QCertBench.DFE.Hoeffding

/-!
# DFE: the outcome stage (FL11 (6)–(8))

* The Pauli measurement law is a probability law with `E A = tr(σW_k) = √d χ_σ(k)`.
* `Ỹ = ∑_{(i,j)} wᵢ A_ij` with `wᵢ = 1/(ℓ mᵢ √d χ_ρ(kᵢ))` (`estYt_eq_sum`); under `outcomesLaw` the
  terms are independent, so `E Ỹ = ∑ᵢ mᵢ wᵢ √d χ_σ(kᵢ) = Y` (when every `mᵢ ≥ 1`, which holds when
  `χ_ρ(kᵢ) ≠ 0`).
* Hoeffding: `|wᵢ A_ij| ≤ |wᵢ|`, and `∑_{(i,j)} wᵢ² = ∑ᵢ 1/(ℓ² mᵢ d χ_ρ(kᵢ)²) ≤ ε²/(2 log(2/δ))` by
  the choice (6) of `mᵢ`; so `Pr[|Ỹ − Y| ≥ ε] ≤ 2 exp(−log(2/δ)) = δ`.
-/

namespace QCertBench.DFE

open Matrix MeasureTheory ProbabilityTheory QCertBench.CIRCUIT QCertBench.PAULI
  QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

/-! ## The Pauli measurement -/

theorem abs_outVal (b : Bool) : |outVal b| = 1 := by
  cases b <;> simp [outVal]

theorem pauliMeasLaw_univ {σ : Op n} (hσ : IsDensity σ) (k : PauliIndex n) :
    pauliMeasLaw σ k Set.univ = 1 := by
  simp only [pauliMeasLaw, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  have hsum : (σ * pauliProj k true).trace.re + (σ * pauliProj k false).trace.re = 1 := by
    rw [trace_pauliProj hσ, trace_pauliProj hσ]
    simp only [outVal, if_true, Bool.false_eq_true, if_false]
    ring
  rw [← ENNReal.ofReal_add (pauliProj_prob_nonneg hσ k true) (pauliProj_prob_nonneg hσ k false),
    hsum, ENNReal.ofReal_one]

theorem pauliMeasLaw_isProb {σ : Op n} (hσ : IsDensity σ) (k : PauliIndex n) :
    IsProbabilityMeasure (pauliMeasLaw σ k) := ⟨pauliMeasLaw_univ hσ k⟩

theorem integral_pauliMeasLaw {σ : Op n} (hσ : IsDensity σ) (k : PauliIndex n) (f : Bool → ℝ) :
    ∫ b, f b ∂(pauliMeasLaw σ k) =
      (σ * pauliProj k true).trace.re * f true + (σ * pauliProj k false).trace.re * f false := by
  rw [pauliMeasLaw, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (pauliProj_prob_nonneg hσ k true),
    ENNReal.toReal_ofReal (pauliProj_prob_nonneg hσ k false), smul_eq_mul, smul_eq_mul]
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- `E A = √d χ_σ(k)`. -/
theorem integral_outVal {σ : Op n} (hσ : IsDensity σ) (k : PauliIndex n) :
    ∫ b, outVal b ∂(pauliMeasLaw σ k) = Real.sqrt (dim n) * chiR σ k := by
  rw [integral_pauliMeasLaw hσ, trace_pauliProj hσ, trace_pauliProj hσ, sqrt_mul_chiR]
  simp only [outVal, if_true, Bool.false_eq_true, if_false]
  ring

/-! ## `Ỹ` as a weighted sum over the slots -/

/-- The weight `wᵢ = 1/(ℓ mᵢ √d χ_ρ(kᵢ))` of every outcome of setting `i` in `Ỹ`. -/
def wt (ρ : Op n) (ε δ : ℝ) {ℓ : ℕ} (ks : Fin ℓ → PauliIndex n) (i : Fin ℓ) : ℝ :=
  1 / ℓ * (1 / (copies ρ ℓ ε δ (ks i) * Real.sqrt (dim n) * chiR ρ (ks i)))

/-- The term `wᵢ A_ij` of slot `(i, j)`. -/
def slotVar (ρ : Op n) (ε δ : ℝ) {ℓ : ℕ} (ks : Fin ℓ → PauliIndex n) (p : Slot ρ ℓ ε δ ks)
    (A : Slot ρ ℓ ε δ ks → Bool) : ℝ :=
  wt ρ ε δ ks p.1 * outVal (A p)

theorem estYt_eq_sum (ρ : Op n) (ε δ : ℝ) {ℓ : ℕ} (ks : Fin ℓ → PauliIndex n)
    (A : Slot ρ ℓ ε δ ks → Bool) : estYt ρ ε δ ks A = ∑ p, slotVar ρ ε δ ks p A := by
  rw [Fintype.sum_sigma]
  simp only [estYt, estXt, slotVar, wt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem abs_slotVar_le (ρ : Op n) (ε δ : ℝ) {ℓ : ℕ} (ks : Fin ℓ → PauliIndex n)
    (p : Slot ρ ℓ ε δ ks) (A : Slot ρ ℓ ε δ ks → Bool) :
    |slotVar ρ ε δ ks p A| ≤ |wt ρ ε δ ks p.1| := by
  rw [slotVar, abs_mul, abs_outVal, mul_one]

theorem outcomesLaw_isProb {σ : Op n} (hσ : IsDensity σ) (ρ : Op n) (ε δ : ℝ) {ℓ : ℕ}
    (ks : Fin ℓ → PauliIndex n) : IsProbabilityMeasure (outcomesLaw ρ σ ε δ ks) := by
  haveI : ∀ k, IsProbabilityMeasure (pauliMeasLaw σ k) := pauliMeasLaw_isProb hσ
  unfold outcomesLaw; infer_instance

theorem slot_iIndep {σ : Op n} (hσ : IsDensity σ) (ρ : Op n) (ε δ : ℝ) {ℓ : ℕ}
    (ks : Fin ℓ → PauliIndex n) : iIndepFun (slotVar ρ ε δ ks) (outcomesLaw ρ σ ε δ ks) := by
  haveI : ∀ k, IsProbabilityMeasure (pauliMeasLaw σ k) := pauliMeasLaw_isProb hσ
  have hX : ∀ p : Slot ρ ℓ ε δ ks, AEMeasurable (fun b : Bool => wt ρ ε δ ks p.1 * outVal b)
      (pauliMeasLaw σ (ks p.1)) := fun _ => (measurable_of_countable _).aemeasurable
  have h := iIndepFun_pi (ι := Slot ρ ℓ ε δ ks) (Ω := fun _ => Bool)
    (μ := fun p : Slot ρ ℓ ε δ ks => pauliMeasLaw σ (ks p.1)) (𝓧 := fun _ => ℝ)
    (X := fun (p : Slot ρ ℓ ε δ ks) (b : Bool) => wt ρ ε δ ks p.1 * outVal b) hX
  exact h

theorem integral_slotVar {σ : Op n} (hσ : IsDensity σ) (ρ : Op n) (ε δ : ℝ) {ℓ : ℕ}
    (ks : Fin ℓ → PauliIndex n) (p : Slot ρ ℓ ε δ ks) :
    ∫ A, slotVar ρ ε δ ks p A ∂(outcomesLaw ρ σ ε δ ks) =
      wt ρ ε δ ks p.1 * (Real.sqrt (dim n) * chiR σ (ks p.1)) := by
  haveI : ∀ k, IsProbabilityMeasure (pauliMeasLaw σ k) := pauliMeasLaw_isProb hσ
  simp only [slotVar]
  rw [integral_const_mul]
  congr 1
  have h := integral_comp_eval (μ := fun p : Slot ρ ℓ ε δ ks => pauliMeasLaw σ (ks p.1)) (i := p)
    (f := outVal) (measurable_of_countable _).aestronglyMeasurable
  rw [outcomesLaw, h, integral_outVal hσ]

/-! ## The number of copies -/

theorem copies_pos {ρ : Op n} {ℓ : ℕ} {ε δ : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ < 1) {k : PauliIndex n} (hk : chiR ρ k ≠ 0) : 0 < copies ρ ℓ ε δ k := by
  unfold copies
  apply Nat.ceil_pos.2
  have hL := log_two_div_pos hδ hδ1
  have hχ : 0 < chiR ρ k ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk))
  have hd : (0 : ℝ) < dim n := by positivity
  exact mul_pos (div_pos two_pos (mul_pos (mul_pos (mul_pos hd hχ) (Nat.cast_pos.2 hℓ))
    (pow_pos hε 2))) hL

theorem wt_ne_zero {ρ : Op n} {ℓ : ℕ} {ε δ : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ < 1) (ks : Fin ℓ → PauliIndex n) (i : Fin ℓ) (hk : chiR ρ (ks i) ≠ 0) :
    wt ρ ε δ ks i ≠ 0 := by
  unfold wt
  exact mul_ne_zero (one_div_ne_zero (Nat.cast_ne_zero.2 hℓ.ne'))
    (one_div_ne_zero (mul_ne_zero (mul_ne_zero
      (Nat.cast_ne_zero.2 (copies_pos hℓ hε hδ hδ1 hk).ne') (sqrt_dim_pos n).ne') hk))

/-- `∑ᵢ mᵢ wᵢ √d χ_σ(kᵢ) = Y`. -/
theorem sum_wt_mean {ρ : Op n} {ℓ : ℕ} {ε δ : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ < 1) {ks : Fin ℓ → PauliIndex n} (hks : ∀ i, chiR ρ (ks i) ≠ 0) (σ : Op n) :
    ∑ p : Slot ρ ℓ ε δ ks, wt ρ ε δ ks p.1 * (Real.sqrt (dim n) * chiR σ (ks p.1)) =
      estY ρ σ ks := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, estY,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha : (copies ρ ℓ ε δ (ks i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (copies_pos hℓ hε hδ hδ1 (hks i)).ne'
  have hs := (sqrt_dim_pos n).ne'
  have hk := hks i
  have hl : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
  simp only [wt, estX]
  first | (field_simp; ring) | field_simp

/-- `2 log(2/δ) mᵢ wᵢ² ≤ ε²/ℓ`, from the choice (6) of `mᵢ`. -/
theorem copies_wt_sq_le {ρ : Op n} {ℓ : ℕ} {ε δ : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ < 1) (ks : Fin ℓ → PauliIndex n) (i : Fin ℓ) (hk : chiR ρ (ks i) ≠ 0) :
    2 * Real.log (2 / δ) * ((copies ρ ℓ ε δ (ks i) : ℝ) * wt ρ ε δ ks i ^ 2) ≤ ε ^ 2 / ℓ := by
  have hL : 0 < Real.log (2 / δ) := log_two_div_pos hδ hδ1
  have hχ2 : 0 < chiR ρ (ks i) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk))
  have hd : (0 : ℝ) < dim n := by positivity
  have hℓr : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  have hapos : (0 : ℝ) < copies ρ ℓ ε δ (ks i) := Nat.cast_pos.2 (copies_pos hℓ hε hδ hδ1 hk)
  have hceil : 2 / (dim n * chiR ρ (ks i) ^ 2 * ℓ * ε ^ 2) * Real.log (2 / δ) ≤
      (copies ρ ℓ ε δ (ks i) : ℝ) := Nat.le_ceil _
  have hs2 : Real.sqrt (dim n) ^ 2 = dim n := Real.sq_sqrt hd.le
  have hs : 0 < Real.sqrt (dim n) := sqrt_dim_pos n
  unfold wt
  generalize (copies ρ ℓ ε δ (ks i) : ℝ) = a at hapos hceil ⊢
  generalize chiR ρ (ks i) = χ at hk hχ2 hceil ⊢
  generalize Real.log (2 / δ) = L at hL hceil ⊢
  generalize Real.sqrt (dim n) = s at hs2 hs ⊢
  generalize dim n = d at hd hs2 hceil ⊢
  generalize (ℓ : ℝ) = l at hℓr hceil ⊢
  subst hs2
  have hden : 0 < s ^ 2 * χ ^ 2 * l * ε ^ 2 :=
    mul_pos (mul_pos (mul_pos (pow_pos hs 2) hχ2) hℓr) (pow_pos hε 2)
  have h' : 2 * L ≤ a * (s ^ 2 * χ ^ 2 * l * ε ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden] at hceil; exact hceil
  have ha0 := hapos.ne'
  have hs0 := hs.ne'
  have hl0 := hℓr.ne'
  have hw : a * (1 / l * (1 / (a * s * χ))) ^ 2 = 1 / (l ^ 2 * (a * (s ^ 2 * χ ^ 2))) := by
    first | (field_simp; ring) | field_simp
  rw [hw, mul_one_div, div_le_div_iff₀
    (mul_pos (pow_pos hℓr 2) (mul_pos hapos (mul_pos (pow_pos hs 2) hχ2))) hℓr]
  nlinarith [mul_le_mul_of_nonneg_right h' hℓr.le]

theorem sum_slot_wt_sq (ρ : Op n) (ε δ : ℝ) {ℓ : ℕ} (ks : Fin ℓ → PauliIndex n) :
    ∑ p : Slot ρ ℓ ε δ ks, |wt ρ ε δ ks p.1| ^ 2 =
      ∑ i, (copies ρ ℓ ε δ (ks i) : ℝ) * wt ρ ε δ ks i ^ 2 := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq_abs]

/-! ## FL11 (8) and `E Ỹ = Y` -/

theorem integral_estYt {σ : Op n} (hσ : IsDensity σ) {ρ : Op n} {ℓ : ℕ} {ε δ : ℝ} (hℓ : 0 < ℓ)
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) {ks : Fin ℓ → PauliIndex n}
    (hks : ∀ i, chiR ρ (ks i) ≠ 0) :
    ∫ A, estYt ρ ε δ ks A ∂(outcomesLaw ρ σ ε δ ks) = estY ρ σ ks := by
  haveI := outcomesLaw_isProb hσ ρ ε δ ks
  simp only [estYt_eq_sum]
  rw [integral_finsetSum _ fun p _ => Integrable.of_finite]
  simp only [integral_slotVar hσ]
  exact sum_wt_mean hℓ hε hδ hδ1 hks σ

/-- **The Pauli measurement and `E Ỹ = Y`.** -/
theorem outcomeMean : OutcomeMean := by
  intro n σ hσ
  refine ⟨fun k => ⟨pauliMeasLaw_isProb hσ k, integral_outVal hσ k⟩, ?_⟩
  intro ψ ε δ ℓ ks _ hε hδ hδ1 hℓ hks
  exact integral_estYt hσ hℓ hε hδ hδ1 hks

/-- **FL11 (8).** -/
theorem eq8 : Eq8 := by
  intro n ψ σ ε δ ℓ ks _ hσ hε hδ hδ1 hℓ hks
  haveI := outcomesLaw_isProb hσ (ketbra ψ) ε δ ks
  have hH := hoeffding_abs (slot_iIndep hσ (ketbra ψ) ε δ ks)
    (fun _ => measurable_of_countable _) (fun p => abs_nonneg (wt (ketbra ψ) ε δ ks p.1))
    (abs_slotVar_le (ketbra ψ) ε δ ks) hε.le
  have hset : {A | ε ≤ |estYt (ketbra ψ) ε δ ks A - estY (ketbra ψ) σ ks|} =
      {A | ε ≤ |∑ p, (slotVar (ketbra ψ) ε δ ks p A -
        ∫ A', slotVar (ketbra ψ) ε δ ks p A' ∂(outcomesLaw (ketbra ψ) σ ε δ ks))|} := by
    ext A
    simp only [Set.mem_setOf_eq]
    rw [Finset.sum_sub_distrib, ← estYt_eq_sum]
    simp only [integral_slotVar hσ]
    rw [sum_wt_mean hℓ hε hδ hδ1 hks σ]
  rw [hset]
  refine hH.trans (hoeffding_tail_le hδ hδ1 ?_ ?_)
  · rw [sum_slot_wt_sq]
    refine Finset.sum_pos' (fun i _ => by positivity) ⟨⟨0, hℓ⟩, Finset.mem_univ _, ?_⟩
    exact mul_pos (Nat.cast_pos.2 (copies_pos hℓ hε hδ hδ1 (hks _)))
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2
        (wt_ne_zero hℓ hε hδ hδ1 ks _ (hks _)))))
  · rw [sum_slot_wt_sq, Finset.mul_sum]
    calc ∑ i, 2 * Real.log (2 / δ) * ((copies (ketbra ψ) ℓ ε δ (ks i) : ℝ) *
            wt (ketbra ψ) ε δ ks i ^ 2)
        ≤ ∑ _i : Fin ℓ, ε ^ 2 / ℓ :=
          Finset.sum_le_sum fun i _ => copies_wt_sq_le hℓ hε hδ hδ1 ks i (hks i)
      _ = ε ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
          field_simp

end

end QCertBench.DFE
