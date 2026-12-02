import QCertBench.MEDMEANS.Statement

/-!
# MEDMEANS: Chebyshev for one group mean

`GroupChebyshev`. The mean of `N` independent copies of `X` has expectation `𝔼[X]` and variance
`Var X/N` (Mathlib's `IndepFun.variance_sum` and `variance_smul`). Chebyshev's inequality
(`meas_ge_le_variance_div_sq`) then gives `Pr[|mean − 𝔼X| ≥ ε] ≤ Var X/(Nε²) ≤ σ²/(Nε²)`.
-/

namespace QCertBench.MEDMEANS

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `groupMean Z = (1/N) • ∑_j Z_j` as functions. -/
lemma groupMean_eq {N : ℕ} (Z : Fin N → Ω → ℝ) : groupMean Z = (N : ℝ)⁻¹ • ∑ j, Z j := by
  funext ω
  simp [groupMean, Finset.sum_apply]

lemma measurable_groupMean {N : ℕ} {Z : Fin N → Ω → ℝ} (hZ : ∀ j, Measurable (Z j)) :
    Measurable (groupMean Z) := by
  exact measurable_const.mul (Finset.measurable_sum _ fun j _ => hZ j)

/-- The group mean of identically distributed copies of `X` has the mean of `X`. -/
lemma integral_groupMean [IsProbabilityMeasure P] {X : Ω → ℝ} {N : ℕ} (hN : 0 < N)
    {Z : Fin N → Ω → ℝ} (hX : MemLp X 2 P) (hId : ∀ j, IdentDistrib (Z j) X P P) :
    ∫ ω, groupMean Z ω ∂P = ∫ ω, X ω ∂P := by
  have hint : ∀ j, Integrable (Z j) P := fun j =>
    ((hId j).memLp_iff.mpr hX).integrable (by norm_num)
  simp only [groupMean]
  rw [integral_const_mul, integral_finset_sum _ fun j _ => hint j]
  simp only [fun j => (hId j).integral_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- **`GroupChebyshev`.** -/
theorem groupChebyshev : GroupChebyshev := by
  intro Ω _ P _ X σ ε N Z hε hN hX hvar hZ hind hId
  have hZ2 : ∀ j, MemLp (Z j) 2 P := fun j => (hId j).memLp_iff.mpr hX
  have hsum2 : MemLp (∑ j, Z j) 2 P := memLp_finset_sum' _ fun j _ => hZ2 j
  have hmean2 : MemLp (groupMean Z) 2 P := by
    rw [groupMean_eq]
    exact hsum2.const_smul _
  have hvarsum : variance (∑ j, Z j) P = ∑ j, variance (Z j) P :=
    IndepFun.variance_sum (fun j _ => hZ2 j) fun i _ j _ hij => hind.indepFun hij
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hvarmean : variance (groupMean Z) P = variance X P / N := by
    rw [groupMean_eq, variance_smul, hvarsum]
    simp only [fun j => (hId j).variance_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hcheb := meas_ge_le_variance_div_sq hmean2 hε
  rw [integral_groupMean hN hX hId, hvarmean] at hcheb
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [div_div]
  exact div_le_div_of_nonneg_right hvar (by positivity)

end QCertBench.MEDMEANS
