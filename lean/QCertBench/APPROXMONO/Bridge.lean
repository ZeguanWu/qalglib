import QCertBench.APPROXMONO.Pattern

/-!
# APPROXMONO: from random signs to sign patterns

An expectation of a function of `D_s`, for any family of signs, is the average over the `2^s` patterns:
independence gives each pattern the probability `2^{−s}`, and almost surely some pattern occurs.
-/

namespace QCertBench.APPROXMONO

open MeasureTheory ProbabilityTheory

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {s : ℕ}
  {Y : Fin s → Ω → ℤ}

/-- The event that the signs follow the pattern `σ`. -/
def patternEvent (Y : Fin s → Ω → ℤ) (σ : Fin s → Bool) : Set Ω :=
  ⋂ i ∈ (Finset.univ : Finset (Fin s)), Y i ⁻¹' {signVal (σ i)}

theorem measurableSet_patternEvent (h : IsSignFamily P Y) (σ : Fin s → Bool) :
    MeasurableSet (patternEvent Y σ) :=
  Finset.measurableSet_biInter _ fun i _ => h.measurable i (MeasurableSet.of_discrete)

/-- One sign takes a given value with probability `1/2`. -/
theorem IsSignFamily.prob_signVal (h : IsSignFamily P Y) (i : Fin s) (b : Bool) :
    P.real (Y i ⁻¹' {signVal b}) = 1 / 2 := by
  cases b
  · exact h.prob_neg_one i
  · exact h.prob_one i

/-- **Each pattern has probability `2^{−s}`**, by independence. -/
theorem IsSignFamily.prob_patternEvent (h : IsSignFamily P Y) (σ : Fin s → Bool) :
    P.real (patternEvent Y σ) = ((2 : ℝ) ^ s)⁻¹ := by
  have hind := h.indep.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun i => {signVal (σ i)}) (fun _ _ => MeasurableSet.of_discrete)
  rw [Measure.real, patternEvent, hind, ENNReal.toReal_prod]
  have : ∀ i ∈ (Finset.univ : Finset (Fin s)),
      (P (Y i ⁻¹' {signVal (σ i)})).toReal = 1 / 2 := fun i _ => h.prob_signVal i (σ i)
  rw [Finset.prod_congr rfl this]
  simp

/-- Almost surely every `Y i` is `1` or `−1`. -/
theorem IsSignFamily.ae_sign (h : IsSignFamily P Y) :
    ∀ᵐ ω ∂P, ∀ i, Y i ω = 1 ∨ Y i ω = -1 := by
  rw [ae_all_iff]
  intro i
  have hm1 : MeasurableSet {ω | Y i ω = 1} := h.measurable i (MeasurableSet.singleton (1 : ℤ))
  have hm2 : MeasurableSet {ω | Y i ω = -1} := h.measurable i (MeasurableSet.singleton (-1 : ℤ))
  have hdisj : Disjoint {ω | Y i ω = 1} {ω | Y i ω = -1} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    omega
  have hunion : P.real ({ω | Y i ω = 1} ∪ {ω | Y i ω = -1}) = 1 := by
    rw [measureReal_union hdisj hm2, h.prob_one i, h.prob_neg_one i]
    norm_num
  have hone : P ({ω | Y i ω = 1} ∪ {ω | Y i ω = -1}) = 1 := by
    rw [Measure.real, ENNReal.toReal_eq_one_iff] at hunion
    exact hunion
  have hae := (prob_compl_eq_zero_iff (hm1.union hm2)).2 hone
  rw [ae_iff]
  refine measure_mono_null ?_ hae
  intro ω hω
  simpa using hω

/-- On a point where all signs are `±1`, it follows exactly one pattern. -/
theorem sum_indicator_patternEvent (g : ℤ → ℝ) {ω : Ω} (hω : ∀ i, Y i ω = 1 ∨ Y i ω = -1) :
    ∑ σ : Fin s → Bool, (patternEvent Y σ).indicator (fun _ => g (patternSum σ)) ω =
      g (sumY Y ω) := by
  classical
  let σ₀ : Fin s → Bool := fun i => decide (Y i ω = 1)
  have hval : ∀ i, signVal (σ₀ i) = Y i ω := by
    intro i
    rcases hω i with h | h <;> simp [σ₀, signVal, h]
  have hmem : ∀ σ : Fin s → Bool, ω ∈ patternEvent Y σ ↔ σ = σ₀ := by
    intro σ
    simp only [patternEvent, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_univ, forall_true_left]
    constructor
    · intro hσ
      funext i
      have h1 := hσ i
      rw [← hval i] at h1
      cases hi : σ i <;> cases hj : σ₀ i <;> simp_all [signVal]
    · rintro rfl i
      exact (hval i).symm
  rw [Finset.sum_eq_single σ₀]
  · rw [Set.indicator_of_mem ((hmem σ₀).2 rfl), patternSum, sumY]
    simp only [hval]
  · intro σ _ hne
    exact Set.indicator_of_notMem (fun hin => hne ((hmem σ).1 hin)) _
  · simp

/-- **The bridge:** `E[g(D_s)]` is the average of `g(D)` over the patterns, and `g(D_s)` is integrable. -/
theorem IsSignFamily.integrable_and_integral (h : IsSignFamily P Y) (g : ℤ → ℝ) :
    Integrable (fun ω => g (sumY Y ω)) P ∧
      ∫ ω, g (sumY Y ω) ∂P = ((2 : ℝ) ^ s)⁻¹ * ∑ σ : Fin s → Bool, g (patternSum σ) := by
  have hae : (fun ω => ∑ σ : Fin s → Bool,
      (patternEvent Y σ).indicator (fun _ => g (patternSum σ)) ω) =ᵐ[P]
        fun ω => g (sumY Y ω) := by
    filter_upwards [h.ae_sign] with ω hω
    exact sum_indicator_patternEvent g hω
  have hint : ∀ σ : Fin s → Bool,
      Integrable ((patternEvent Y σ).indicator (fun _ => g (patternSum σ))) P := fun σ =>
    (integrable_const _).indicator (measurableSet_patternEvent h σ)
  constructor
  · exact (integrable_finsetSum _ fun σ _ => hint σ).congr hae
  · rw [← integral_congr_ae hae, integral_finsetSum _ fun σ _ => hint σ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_indicator_const _ (measurableSet_patternEvent h σ), h.prob_patternEvent σ]
    simp

/-- `D_s` is measurable. -/
theorem IsSignFamily.measurable_sumY (h : IsSignFamily P Y) : Measurable (sumY Y) := by
  unfold sumY
  exact Finset.measurable_fun_sum _ fun i _ => h.measurable i

/-- **The probability of an event of `D_s`** is the fraction of the patterns in it. -/
theorem IsSignFamily.prob_eq (h : IsSignFamily P Y) (q : ℤ → Prop) [DecidablePred q] :
    P.real {ω | q (sumY Y ω)} =
      ((2 : ℝ) ^ s)⁻¹ * ∑ σ : Fin s → Bool, if q (patternSum σ) then 1 else 0 := by
  rw [← (h.integrable_and_integral fun z => if q z then 1 else 0).2]
  have hS : MeasurableSet {ω | q (sumY Y ω)} := h.measurable_sumY (MeasurableSet.of_discrete (s := {z | q z}))
  have : (fun ω => if q (sumY Y ω) then (1 : ℝ) else 0) =
      {ω | q (sumY Y ω)}.indicator 1 := by
    funext ω
    by_cases hq : q (sumY Y ω) <;> simp [hq]
  rw [this, integral_indicator_one hS]

end

end QCertBench.APPROXMONO
