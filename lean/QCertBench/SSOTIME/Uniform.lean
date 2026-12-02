import QCertBench.SSOTIME.Statement
import QCertBench.SSOHAM.Schedule

/-!
# SSOTIME: the uniform time and the expected total times (p. 3, Eqs. (26), (32))

Proves `uniformTimeClaim : UniformTime` and `times : Times`.
* `uniformTime τ` is `τ⁻¹ · Lebesgue` on `[0, τ]`: total mass `1`, carried by `[0, τ]`, averages `τ⁻¹ ∫₀^τ`
  (Mathlib's `integral_smul_measure`, `integral_Icc_eq_integral_Ioc`), mean `τ/2` (`integral_id`).
* The expected total time of independent draws is the sum of the means: linearity (`integral_finsetSum`) and the
  marginals of the product measure (`measurePreserving_eval`, `integral_map`).
* Every run in the box `t^j ∈ [0, τ_j]` has total time `≤ ∑ τ_j = 2 ∑ ⟨t^j⟩`.
-/

namespace QCertBench.SSOTIME

open MeasureTheory Set
open QCertBench.SSOHAM (gapStar sNat va vb)

noncomputable section

/-! ## The uniform time -/

theorem uniformTime_univ {τ : ℝ} (hτ : 0 < τ) : uniformTime τ univ = 1 := by
  rw [uniformTime, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc,
    sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hτ).ne' ENNReal.ofReal_ne_top

theorem isProbabilityMeasure_uniformTime {τ : ℝ} (hτ : 0 < τ) : IsProbabilityMeasure (uniformTime τ) :=
  ⟨uniformTime_univ hτ⟩

theorem uniformTime_compl (τ : ℝ) : uniformTime τ (Icc 0 τ)ᶜ = 0 := by
  rw [uniformTime, Measure.smul_apply, Measure.restrict_apply' measurableSet_Icc, compl_inter_self, measure_empty,
    smul_zero]

/-- Averages over `uniformTime τ` are `τ⁻¹ ∫₀^τ` (item `RANDDEPHASE`'s form). -/
theorem integral_uniformTime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {τ : ℝ} (hτ : 0 < τ)
    (f : ℝ → E) : ∫ t, f t ∂(uniformTime τ) = τ⁻¹ • ∫ t in (0 : ℝ)..τ, f t := by
  rw [uniformTime, integral_smul_measure, intervalIntegral.integral_of_le hτ.le, ← integral_Icc_eq_integral_Ioc,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hτ.le]

theorem meanTime_eq {τ : ℝ} (hτ : 0 < τ) : meanTime τ = τ / 2 := by
  rw [meanTime, integral_uniformTime hτ, integral_id, smul_eq_mul]
  field_simp
  ring

theorem integrable_id_uniformTime {τ : ℝ} (hτ : 0 < τ) : Integrable (fun t : ℝ => t) (uniformTime τ) := by
  have h : IntegrableOn (fun t : ℝ => t) (Icc 0 τ) volume := continuous_id.integrableOn_Icc
  exact h.smul_measure (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hτ).ne')

/-- **`UniformTime`**. -/
theorem uniformTimeClaim : UniformTime := by
  intro τ hτ
  exact ⟨isProbabilityMeasure_uniformTime hτ, uniformTime_compl τ, fun E _ _ _ f => integral_uniformTime hτ f,
    meanTime_eq hτ⟩

/-! ## Independent times -/

section Law

variable (τ : ℕ → ℝ) (q : ℕ)

theorem integral_eval_timesLaw (hτ : ∀ j, 0 < τ j) (j : Finset.Icc 1 q) :
    ∫ t, t j ∂(timesLaw τ q) = meanTime (τ j) := by
  have : ∀ i : Finset.Icc 1 q, IsProbabilityMeasure (uniformTime (τ i)) :=
    fun i => isProbabilityMeasure_uniformTime (hτ i)
  have hmp := measurePreserving_eval (fun i : Finset.Icc 1 q => uniformTime (τ i)) j
  have h1 := integral_map (μ := timesLaw τ q) (φ := Function.eval j) (measurable_pi_apply j).aemeasurable
    (f := fun x : ℝ => x) aestronglyMeasurable_id
  rw [show Measure.map (Function.eval j) (timesLaw τ q) = uniformTime (τ j) from hmp.map_eq] at h1
  rw [meanTime, h1]

theorem integrable_eval_timesLaw (hτ : ∀ j, 0 < τ j) (j : Finset.Icc 1 q) :
    Integrable (fun t : Finset.Icc 1 q → ℝ => t j) (timesLaw τ q) := by
  have : ∀ i : Finset.Icc 1 q, IsProbabilityMeasure (uniformTime (τ i)) :=
    fun i => isProbabilityMeasure_uniformTime (hτ i)
  have hmp := measurePreserving_eval (fun i : Finset.Icc 1 q => uniformTime (τ i)) j
  exact hmp.integrable_comp_of_integrable (g := fun x : ℝ => x) (integrable_id_uniformTime (hτ j))

/-- The expected total time of the independent draws is `∑_j ⟨t^j⟩`. -/
theorem integral_sum_timesLaw (hτ : ∀ j, 0 < τ j) :
    ∫ t, ∑ j, t j ∂(timesLaw τ q) = ∑ j ∈ Finset.Icc 1 q, meanTime (τ j) := by
  rw [integral_finsetSum _ (fun j _ => integrable_eval_timesLaw τ q hτ j), ← Finset.sum_coe_sort (Finset.Icc 1 q)]
  exact Finset.sum_congr rfl fun j _ => integral_eval_timesLaw τ q hτ j

/-- Almost every run has `t^j ∈ [0, τ_j]` for every `j`. -/
theorem ae_mem_box (hτ : ∀ j, 0 < τ j) :
    ∀ᵐ t ∂(timesLaw τ q), ∀ j : Finset.Icc 1 q, t j ∈ Icc 0 (τ j) := by
  have : ∀ i : Finset.Icc 1 q, IsProbabilityMeasure (uniformTime (τ i)) :=
    fun i => isProbabilityMeasure_uniformTime (hτ i)
  rw [ae_all_iff]
  intro j
  have hmp := measurePreserving_eval (fun i : Finset.Icc 1 q => uniformTime (τ i)) j
  have h0 : ∀ᵐ x ∂(uniformTime (τ j)), x ∈ Icc 0 (τ j) := ae_iff.2 (uniformTime_compl (τ j))
  exact hmp.quasiMeasurePreserving.ae h0

theorem sum_tau_eq (hτ : ∀ j, 0 < τ j) :
    ∑ j ∈ Finset.Icc 1 q, τ j = 2 * ∑ j ∈ Finset.Icc 1 q, meanTime (τ j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [meanTime_eq (hτ j)]
  ring

/-- Every run in the box has total time at most `2 ∑_j ⟨t^j⟩`. -/
theorem sum_le_of_mem_box (hτ : ∀ j, 0 < τ j) (t : Finset.Icc 1 q → ℝ)
    (ht : ∀ j : Finset.Icc 1 q, t j ∈ Icc 0 (τ j)) :
    ∑ j, t j ≤ 2 * ∑ j ∈ Finset.Icc 1 q, meanTime (τ j) := by
  rw [← sum_tau_eq τ q hτ, ← Finset.sum_coe_sort (Finset.Icc 1 q)]
  exact Finset.sum_le_sum fun j _ => (ht j).2

end Law

/-! ## The two algorithms -/

theorem gapStar_pos {κ : ℝ} (hκ : 1 ≤ κ) (s : ℝ) : 0 < gapStar κ s :=
  SSOHAM.gapStar_pos' (by linarith) s

theorem tau1_pos {κ : ℝ} (hκ : 1 ≤ κ) (q j : ℕ) : 0 < tau1 κ q j :=
  div_pos (by positivity) (gapStar_pos hκ _)

theorem tau2_pos {κ : ℝ} (hκ : 1 ≤ κ) (q j : ℕ) : 0 < tau2 κ q j :=
  div_pos (by positivity) (Real.sqrt_pos.2 (gapStar_pos hκ _))

theorem meanTime_tau1 {κ : ℝ} (hκ : 1 ≤ κ) (q j : ℕ) :
    meanTime (tau1 κ q j) = Real.pi / gapStar κ (sGridq κ q j) := by
  rw [meanTime_eq (tau1_pos hκ q j), tau1]
  ring

theorem meanTime_tau2 {κ : ℝ} (hκ : 1 ≤ κ) (q j : ℕ) :
    meanTime (tau2 κ q j) = Real.pi / Real.sqrt (gapStar κ (sGridq κ q j)) := by
  rw [meanTime_eq (tau2_pos hκ q j), tau2]
  ring

/-- **Eq. (26)**. -/
theorem T1_eq {κ : ℝ} (hκ : 1 ≤ κ) (q : ℕ) :
    T1 κ q = Real.pi * ∑ j ∈ Finset.Icc 1 q, 1 / gapStar κ (sGridq κ q j) := by
  rw [T1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [meanTime_tau1 hκ]
  ring

/-- **Eq. (32)**. -/
theorem T2_eq {κ : ℝ} (hκ : 1 ≤ κ) (q : ℕ) :
    T2 κ q = Real.pi * ∑ j ∈ Finset.Icc 1 q, 1 / Real.sqrt (gapStar κ (sGridq κ q j)) := by
  rw [T2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [meanTime_tau2 hκ]
  ring

/-- **`Times`**. -/
theorem times : Times := by
  intro κ q hκ
  have h1 : ∀ j, 0 < tau1 κ q j := tau1_pos hκ q
  have h2 : ∀ j, 0 < tau2 κ q j := tau2_pos hκ q
  exact ⟨meanTime_tau1 hκ q, meanTime_tau2 hκ q, T1_eq hκ q, T2_eq hκ q,
    integral_sum_timesLaw (tau1 κ q) q h1, integral_sum_timesLaw (tau2 κ q) q h2,
    ae_mem_box (tau1 κ q) q h1, ae_mem_box (tau2 κ q) q h2,
    sum_le_of_mem_box (tau1 κ q) q h1, sum_le_of_mem_box (tau2 κ q) q h2,
    sum_tau_eq (tau1 κ q) q h1, sum_tau_eq (tau2 κ q) q h2⟩

end

end QCertBench.SSOTIME
