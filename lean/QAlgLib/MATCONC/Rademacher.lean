import Mathlib.Probability.Moments.SubGaussian
import QAlgLib.MATCONC.Statement

/-!
# MATCONC: Rademacher families — Hoeffding's inequality, and sign patterns

* Part (b): `rademacherHoeffding : RademacherHoeffding`. By Mathlib's Hoeffding lemma
  (`hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`) each `ξ_ℓ`, which has mean `0` and lies in
  `[−1, 1]` almost surely, is sub-Gaussian with variance proxy `1`; Mathlib's Hoeffding inequality for
  sums (`HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`) bounds each of the two tails.
* For part (a): almost surely the signs follow one of the `2^L` patterns `σ : ι → Bool`, and by
  independence each pattern has probability `2^{−L}`. So Markov's inequality for `e^{θg}`
  (`Tro12` Proposition 3.1, the Laplace transform method) reads
  `Pr{g ≥ t} ≤ e^{−θt} · 2^{−L} ∑_σ e^{θg(σ)}` (`prob_le_laplace`).
-/

namespace QAlgLib.MATCONC

open MeasureTheory ProbabilityTheory

noncomputable section

universe u₁ u₂

/-- The sign of a Boolean. -/
def pm (b : Bool) : ℝ := if b then 1 else -1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} {γ : ι → Ω → ℝ}

namespace IsRademacherFamily

lemma measurableSet_eq (h : IsRademacherFamily P γ) (ℓ : ι) (c : ℝ) :
    MeasurableSet {ω | γ ℓ ω = c} :=
  h.measurable ℓ (measurableSet_singleton c)

/-- One variable takes a given sign with probability `1/2`. -/
lemma prob_pm (h : IsRademacherFamily P γ) (ℓ : ι) (b : Bool) :
    P.real (γ ℓ ⁻¹' {pm b}) = 1 / 2 := by
  cases b
  · exact h.prob_neg_one ℓ
  · exact h.prob_one ℓ

variable [IsProbabilityMeasure P]

/-- Almost surely a Rademacher variable is `1` or `−1`. -/
lemma ae_sign (h : IsRademacherFamily P γ) (ℓ : ι) : ∀ᵐ ω ∂P, γ ℓ ω = 1 ∨ γ ℓ ω = -1 := by
  have hdisj : Disjoint {ω | γ ℓ ω = 1} {ω | γ ℓ ω = -1} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    have h1' : γ ℓ ω = 1 := h1
    have h2' : γ ℓ ω = -1 := h2
    linarith
  have hone : P.real ({ω | γ ℓ ω = 1} ∪ {ω | γ ℓ ω = -1}) = 1 := by
    rw [measureReal_union hdisj (h.measurableSet_eq ℓ (-1)), h.prob_one ℓ, h.prob_neg_one ℓ]
    norm_num
  have hcompl : P.real ({ω | γ ℓ ω = 1} ∪ {ω | γ ℓ ω = -1})ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub ((h.measurableSet_eq ℓ 1).union (h.measurableSet_eq ℓ (-1))), hone,
      sub_self]
  rw [ae_iff]
  exact (measureReal_eq_zero_iff).1 hcompl

/-- A Rademacher variable has mean `0`. -/
lemma integral_eq_zero (h : IsRademacherFamily P γ) (ℓ : ι) : ∫ ω, γ ℓ ω ∂P = 0 := by
  have hae : γ ℓ =ᵐ[P] fun ω => {ω | γ ℓ ω = 1}.indicator (1 : Ω → ℝ) ω -
      {ω | γ ℓ ω = -1}.indicator (1 : Ω → ℝ) ω := by
    filter_upwards [h.ae_sign ℓ] with ω hω
    rcases hω with e | e
    · simp [Set.indicator, e]
      norm_num
    · simp [Set.indicator, e]
      norm_num
  have hi : ∀ c : ℝ, Integrable ({ω | γ ℓ ω = c}.indicator (1 : Ω → ℝ)) P := fun c =>
    (integrable_const (1 : ℝ)).indicator (h.measurableSet_eq ℓ c)
  rw [integral_congr_ae hae, integral_sub (hi 1) (hi (-1)),
    integral_indicator_one (h.measurableSet_eq ℓ 1), integral_indicator_one (h.measurableSet_eq ℓ (-1)),
    h.prob_one ℓ, h.prob_neg_one ℓ, sub_self]

/-! ## Hoeffding's inequality -/

/-- **Hoeffding's lemma** for a Rademacher variable: it is sub-Gaussian with variance proxy `1`. -/
lemma hasSubgaussianMGF (h : IsRademacherFamily P γ) (ℓ : ι) : HasSubgaussianMGF (γ ℓ) 1 P := by
  have hb : ∀ᵐ ω ∂P, γ ℓ ω ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [h.ae_sign ℓ] with ω hω
    rcases hω with e | e <;> rw [e] <;> norm_num
  have h1 := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (h.measurable ℓ).aemeasurable hb
    (h.integral_eq_zero ℓ)
  have e : (‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 = 1 := by
    rw [← NNReal.coe_inj]
    norm_num
  rwa [e] at h1

variable [Fintype ι]

/-- One tail of Hoeffding's inequality. -/
lemma prob_sum_ge_le (h : IsRademacherFamily P γ) (u : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ ℓ, u ℓ * γ ℓ ω} ≤ Real.exp (-(t ^ 2 / (2 * ∑ ℓ, u ℓ ^ 2))) := by
  have hind : iIndepFun (fun ℓ ω => u ℓ * γ ℓ ω) P :=
    h.indep.comp (fun ℓ x => u ℓ * x) fun ℓ => measurable_const_mul (u ℓ)
  have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (s := Finset.univ)
    (fun ℓ _ => (h.hasSubgaussianMGF ℓ).const_mul (u ℓ)) ht
  refine h1.trans_eq ?_
  rw [neg_div, NNReal.coe_sum]
  congr 4
  exact Finset.sum_congr rfl fun ℓ _ => mul_one (u ℓ ^ 2)

/-- Both tails, with the exact sum of squares in the exponent. -/
lemma prob_abs_sum_ge_le (h : IsRademacherFamily P γ) (u : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ ℓ, γ ℓ ω * u ℓ|} ≤ 2 * Real.exp (-(t ^ 2 / (2 * ∑ ℓ, u ℓ ^ 2))) := by
  have h1 := h.prob_sum_ge_le u ht
  have h2 := h.prob_sum_ge_le (fun ℓ => -u ℓ) ht
  simp only [neg_sq] at h2
  have hsub : {ω | t ≤ |∑ ℓ, γ ℓ ω * u ℓ|} ⊆
      {ω | t ≤ ∑ ℓ, u ℓ * γ ℓ ω} ∪ {ω | t ≤ ∑ ℓ, -u ℓ * γ ℓ ω} := by
    intro ω hω
    have hω' : t ≤ |∑ ℓ, γ ℓ ω * u ℓ| := hω
    have e1 : ∑ ℓ, γ ℓ ω * u ℓ = ∑ ℓ, u ℓ * γ ℓ ω := Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
    have e2 : ∑ ℓ, -u ℓ * γ ℓ ω = -∑ ℓ, u ℓ * γ ℓ ω := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ℓ _ => by ring
    rw [e1] at hω'
    rcases le_abs.1 hω' with h3 | h3
    · exact Or.inl h3
    · refine Or.inr ?_
      change t ≤ ∑ ℓ, -u ℓ * γ ℓ ω
      rwa [e2]
  calc P.real {ω | t ≤ |∑ ℓ, γ ℓ ω * u ℓ|}
      ≤ P.real ({ω | t ≤ ∑ ℓ, u ℓ * γ ℓ ω} ∪ {ω | t ≤ ∑ ℓ, -u ℓ * γ ℓ ω}) := measureReal_mono hsub
    _ ≤ P.real {ω | t ≤ ∑ ℓ, u ℓ * γ ℓ ω} + P.real {ω | t ≤ ∑ ℓ, -u ℓ * γ ℓ ω} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(t ^ 2 / (2 * ∑ ℓ, u ℓ ^ 2))) := by linarith

/-! ## Sign patterns -/

variable [DecidableEq ι]

omit [IsProbabilityMeasure P] in
/-- **Each sign pattern has probability `2^{−L}`**, by independence. -/
lemma prob_pattern (h : IsRademacherFamily P γ) (σ : ι → Bool) :
    P.real {ω | ∀ ℓ, γ ℓ ω = pm (σ ℓ)} = (Fintype.card (ι → Bool) : ℝ)⁻¹ := by
  classical
  have hset : {ω | ∀ ℓ, γ ℓ ω = pm (σ ℓ)} =
      ⋂ ℓ ∈ (Finset.univ : Finset ι), γ ℓ ⁻¹' {pm (σ ℓ)} := by
    ext ω
    simp
  have hind := h.indep.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun ℓ => {pm (σ ℓ)}) (fun _ _ => measurableSet_singleton _)
  rw [hset, Measure.real, hind, ENNReal.toReal_prod]
  have h1 : ∀ ℓ ∈ (Finset.univ : Finset ι), (P (γ ℓ ⁻¹' {pm (σ ℓ)})).toReal = 1 / 2 :=
    fun ℓ _ => h.prob_pm ℓ (σ ℓ)
  rw [Finset.prod_congr rfl h1]
  simp

/-- **The Laplace transform method over the sign patterns** (`Tro12` Proposition 3.1): for `θ ≥ 0`,
`Pr{g(γ) ≥ t} ≤ 2^{−L} ∑_σ e^{−θt} e^{θ g(σ)}`. -/
lemma prob_le_laplace (h : IsRademacherFamily P γ) (g : (ι → ℝ) → ℝ) (t : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    P.real {ω | t ≤ g fun ℓ => γ ℓ ω} ≤ (Fintype.card (ι → Bool) : ℝ)⁻¹ *
      ∑ σ : ι → Bool, Real.exp (-(θ * t)) * Real.exp (θ * g fun ℓ => pm (σ ℓ)) := by
  classical
  set good : Finset (ι → Bool) := Finset.univ.filter fun σ => t ≤ g fun ℓ => pm (σ ℓ) with hgood
  have hnull : P.real {ω | ¬∀ ℓ, γ ℓ ω = 1 ∨ γ ℓ ω = -1} = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.1 (ae_all_iff.2 h.ae_sign)
  have hsub : {ω | t ≤ g fun ℓ => γ ℓ ω} ⊆ {ω | ¬∀ ℓ, γ ℓ ω = 1 ∨ γ ℓ ω = -1} ∪
      ⋃ σ ∈ good, {ω | ∀ ℓ, γ ℓ ω = pm (σ ℓ)} := by
    intro ω hω
    by_cases hs : ∀ ℓ, γ ℓ ω = 1 ∨ γ ℓ ω = -1
    · refine Or.inr ?_
      have hσ : ∀ ℓ, γ ℓ ω = pm (decide (γ ℓ ω = 1)) := by
        intro ℓ
        rcases hs ℓ with e | e
        · simp [pm, e]
        · rw [e]
          norm_num [pm]
      have hmem : (fun ℓ => decide (γ ℓ ω = 1)) ∈ good := by
        rw [hgood, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have e : (fun ℓ => pm (decide (γ ℓ ω = 1))) = fun ℓ => γ ℓ ω := funext fun ℓ => (hσ ℓ).symm
        rw [e]
        exact hω
      exact Set.mem_biUnion (Finset.mem_coe.2 hmem) hσ
    · exact Or.inl hs
  have hterm : ∀ σ ∈ good, (1 : ℝ) ≤ Real.exp (-(θ * t)) * Real.exp (θ * g fun ℓ => pm (σ ℓ)) := by
    intro σ hσ
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have h1 := mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hσ).2 hθ
    linarith
  calc P.real {ω | t ≤ g fun ℓ => γ ℓ ω}
      ≤ P.real ({ω | ¬∀ ℓ, γ ℓ ω = 1 ∨ γ ℓ ω = -1} ∪
          ⋃ σ ∈ good, {ω | ∀ ℓ, γ ℓ ω = pm (σ ℓ)}) := measureReal_mono hsub
    _ ≤ 0 + ∑ σ ∈ good, P.real {ω | ∀ ℓ, γ ℓ ω = pm (σ ℓ)} := by
        refine (measureReal_union_le _ _).trans ?_
        rw [hnull]
        exact add_le_add_right (measureReal_biUnion_finset_le _ _) _
    _ = (Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ _σ ∈ good, (1 : ℝ) := by
        rw [zero_add, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => by rw [h.prob_pattern σ, mul_one]
    _ ≤ (Fintype.card (ι → Bool) : ℝ)⁻¹ *
          ∑ σ : ι → Bool, Real.exp (-(θ * t)) * Real.exp (θ * g fun ℓ => pm (σ ℓ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (Finset.sum_le_sum hterm).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun σ _ _ => by positivity)

end IsRademacherFamily

/-- **Part (b)**: Hoeffding's inequality for Rademacher sums, in the form of YZZ26 (20)–(21). -/
theorem rademacherHoeffding : RademacherHoeffding.{u₁, u₂} := by
  intro Ω _ P _ ι _ ξ h u s hs t ht
  rcases ht.eq_or_lt with rfl | htpos
  · have h1 : P.real {ω | (0 : ℝ) ≤ |∑ ℓ, ξ ℓ ω * u ℓ|} ≤ 1 := measureReal_le_one
    refine h1.trans ?_
    norm_num
  rcases (Finset.sum_nonneg fun ℓ (_ : ℓ ∈ Finset.univ) => sq_nonneg (u ℓ)).eq_or_lt with h0 | hpos
  · have hu : ∀ ℓ, u ℓ = 0 := fun ℓ => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun ℓ _ => sq_nonneg (u ℓ)).1 h0.symm ℓ
        (Finset.mem_univ ℓ)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hempty : {ω | t ≤ |∑ ℓ, ξ ℓ ω * u ℓ|} = ∅ := by
      ext ω
      simp [hu, htpos]
    rw [hempty, measureReal_empty]
    positivity
  · refine (h.prob_abs_sum_ge_le u ht).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)

end

end QAlgLib.MATCONC
