import Mathlib.Probability.Moments.SubGaussian

/-!
# DFE: a two-sided Hoeffding bound

For independent real random variables `X_i` with `|X_i| ≤ M_i`,
`Pr[|∑ (X_i − E X_i)| ≥ t] ≤ 2 exp(−t²/(2 ∑ M_i²))`.
This is Mathlib's Hoeffding inequality (`measure_sum_ge_le_of_iIndepFun`) with Hoeffding's lemma
(`hasSubgaussianMGF_of_mem_Icc`), applied to `X` and to `−X`. FL11 uses it for (8) and for the
well-conditioned case.
-/

namespace QCertBench.DFE

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype ι]

theorem hoeffding_param {M : ℝ} (hM : 0 ≤ M) : (((‖M - -M‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = M ^ 2 := by
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_ofNat]
  rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two, abs_of_nonneg hM]; ring

/-- One-sided Hoeffding bound for independent bounded variables. -/
theorem hoeffding_upper {X : ι → Ω → ℝ} (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    {M : ι → ℝ} (hM : ∀ i, 0 ≤ M i) (hb : ∀ i ω, |X i ω| ≤ M i) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i, (X i ω - μ[X i])} ≤ Real.exp (-t ^ 2 / (2 * ∑ i, M i ^ 2)) := by
  have hsub : ∀ i ∈ (Finset.univ : Finset ι),
      HasSubgaussianMGF (fun ω => X i ω - μ[X i]) ((‖M i - -M i‖₊ / 2) ^ 2) μ :=
    fun i _ => hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable
      (ae_of_all _ fun ω => Set.mem_Icc.2 (abs_le.1 (hb i ω)))
  have hind' : iIndepFun (fun i ω => X i ω - μ[X i]) μ :=
    hind.comp (fun i (x : ℝ) => x - ∫ y, X i y ∂μ) fun _ => measurable_id.sub_const _
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind' hsub ht
  have he : ((∑ i, (‖M i - -M i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = ∑ i, M i ^ 2 := by
    rw [NNReal.coe_sum]; exact Finset.sum_congr rfl fun i _ => hoeffding_param (hM i)
  rw [he] at h
  exact h

/-- Two-sided Hoeffding bound for independent bounded variables. -/
theorem hoeffding_abs {X : ι → Ω → ℝ} (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    {M : ι → ℝ} (hM : ∀ i, 0 ≤ M i) (hb : ∀ i ω, |X i ω| ≤ M i) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i, (X i ω - μ[X i])|} ≤ 2 * Real.exp (-t ^ 2 / (2 * ∑ i, M i ^ 2)) := by
  have h1 := hoeffding_upper hind hm hM hb ht
  have h2 := hoeffding_upper (X := fun i ω => -X i ω)
    (hind.comp (fun _ x => -x) fun _ => measurable_neg) (fun i => (hm i).neg) hM
    (fun i ω => by rw [abs_neg]; exact hb i ω) ht
  have hsub : {ω | t ≤ |∑ i, (X i ω - μ[X i])|} ⊆
      {ω | t ≤ ∑ i, (X i ω - μ[X i])} ∪ {ω | t ≤ ∑ i, (-X i ω - ∫ x, -X i x ∂μ)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
    have hneg : ∑ i, (-X i ω - ∫ x, -X i x ∂μ) = -∑ i, (X i ω - μ[X i]) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_neg]; ring
    rw [hneg]
    rcases le_or_gt 0 (∑ i, (X i ω - μ[X i])) with h0 | h0
    · left; rwa [abs_of_nonneg h0] at hω
    · right; rwa [abs_of_neg h0] at hω
  calc μ.real {ω | t ≤ |∑ i, (X i ω - μ[X i])|}
      ≤ μ.real ({ω | t ≤ ∑ i, (X i ω - μ[X i])} ∪
          {ω | t ≤ ∑ i, (-X i ω - ∫ x, -X i x ∂μ)}) := measureReal_mono hsub
    _ ≤ μ.real {ω | t ≤ ∑ i, (X i ω - μ[X i])} +
          μ.real {ω | t ≤ ∑ i, (-X i ω - ∫ x, -X i x ∂μ)} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-t ^ 2 / (2 * ∑ i, M i ^ 2)) := by linarith

/-- `exp(−log(2/δ)) = δ/2`. -/
theorem exp_neg_log_two_div {δ : ℝ} (hδ : 0 < δ) : Real.exp (-Real.log (2 / δ)) = δ / 2 := by
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- The Hoeffding tail `2 exp(−t²/(2s))` is at most `δ` once `0 < s ≤ t²/(2 log(2/δ))`. -/
theorem hoeffding_tail_le {δ t s : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hs : 0 < s)
    (hst : 2 * Real.log (2 / δ) * s ≤ t ^ 2) :
    2 * Real.exp (-t ^ 2 / (2 * s)) ≤ δ := by
  have hL : Real.log (2 / δ) ≤ t ^ 2 / (2 * s) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have : Real.exp (-t ^ 2 / (2 * s)) ≤ Real.exp (-Real.log (2 / δ)) := by
    apply Real.exp_le_exp.2
    rw [neg_div]; linarith
  rw [exp_neg_log_two_div hδ] at this
  linarith

theorem log_two_div_pos {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) : 0 < Real.log (2 / δ) :=
  Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)

end QCertBench.DFE
