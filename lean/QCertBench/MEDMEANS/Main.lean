import QCertBench.MEDMEANS.Cheb
import QCertBench.MEDMEANS.Count
import QCertBench.MEDMEANS.Tail
import QCertBench.MEDMEANS.Group

/-!
# MEDMEANS: median of means and the main theorem

`MedianOfMeans`:
* with `N ≥ 34σ²/ε²`, each group mean fails (`|mean − 𝔼X| ≥ ε`) with probability `p ≤ 1/34`
  (`groupChebyshev`);
* a far median forces at least half of the group means to fail (`card_far_of_isMedian'`);
* for independent group means that happens with probability at most `(K choose ⌈K/2⌉) p^{⌈K/2⌉}`
  (`prob_half_le`), which is at most `2e^{−K/2}` (`choose_mul_pow_le`).

`MedianOfMeansIID` follows through `iIndepFun_row` and `iIndepFun_groupMean`, and `MedianOfMeansDelta`
from `2e^{−K/2} ≤ δ` for `K ≥ 2 ln(2/δ)`.

`statement` is the theorem of item `MEDMEANS`.
-/

namespace QCertBench.MEDMEANS

open MeasureTheory ProbabilityTheory

/-- **HKP's median-of-means guarantee** (Supplementary p. 13, cited to [41, 55]). -/
theorem medianOfMeans : MedianOfMeans := by
  intro Ω _ P _ X σ ε N K Y hε hN hNσ hX hvar hY hrow hId hmeans
  set μ := ∫ ω, X ω ∂P with hμ
  set p := σ ^ 2 / (N * ε ^ 2) with hpdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hp0 : 0 ≤ p := by positivity
  have hp : p ≤ 1 / 34 := by
    rw [hpdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ (by positivity)] at hNσ
    linarith
  have hgroup : ∀ k, P (groupMean (Y k) ⁻¹' {y | ε ≤ |y - μ|}) ≤ ENNReal.ofReal p := by
    intro k
    have h := groupChebyshev Ω P X σ ε N (Y k) hε hN hX hvar (hY k) (hrow k) (hId k)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal h
  have hmeas : MeasurableSet {y : ℝ | ε ≤ |y - μ|} :=
    measurableSet_le measurable_const (measurable_id.sub_const μ).abs
  have htail := prob_half_le hmeans (fun y => ε ≤ |y - μ|) hmeas hgroup
  have hsub : momFar Y μ ε ⊆
      {ω | K ≤ 2 * (Finset.univ.filter fun k => ε ≤ |groupMean (Y k) ω - μ|).card} := by
    rintro ω ⟨m, hm, hfar⟩
    exact card_far_of_isMedian' hm hfar
  calc P.real (momFar Y μ ε)
      ≤ P.real {ω | K ≤ 2 * (Finset.univ.filter fun k => ε ≤ |groupMean (Y k) ω - μ|).card} :=
        measureReal_mono hsub
    _ ≤ (K.choose ((K + 1) / 2) : ℝ) * p ^ ((K + 1) / 2) := by
        rw [measureReal_def]
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) (htail.trans (le_of_eq ?_))
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hp0, ENNReal.ofReal_natCast]
    _ ≤ 2 * Real.exp (-(K : ℝ) / 2) := choose_mul_pow_le K hp0 hp

/-- **Median of means for `NK` independent samples** (the block's form). -/
theorem medianOfMeansIID : MedianOfMeansIID := by
  intro Ω _ P _ X σ ε N K Y hε hN hNσ hX hvar hY hind hId
  exact medianOfMeans Ω P X σ ε N K Y hε hN hNσ hX hvar hY (fun k => iIndepFun_row hind k) hId
    (iIndepFun_groupMean hY hind)

/-- **Median of means with confidence `1 − δ`.** -/
theorem medianOfMeansDelta : MedianOfMeansDelta := by
  intro Ω _ P _ X σ ε δ N K Y hε hδ hN hNσ hK hX hvar hY hind hId
  refine (medianOfMeansIID Ω P X σ ε N K Y hε hN hNσ hX hvar hY hind hId).trans ?_
  have hlog : Real.log (2 / δ) = -Real.log (δ / 2) := by
    rw [← Real.log_inv, inv_div]
  have h1 : -(K : ℝ) / 2 ≤ Real.log (δ / 2) := by linarith
  calc 2 * Real.exp (-(K : ℝ) / 2) ≤ 2 * Real.exp (Real.log (δ / 2)) := by
        gcongr
    _ = δ := by rw [Real.exp_log (by positivity)]; ring

/-- **The theorem of item `MEDMEANS`.** -/
theorem statement : Statement :=
  ⟨groupChebyshev, medianOfMeans, medianOfMeansIID, medianOfMeansDelta⟩

end QCertBench.MEDMEANS
