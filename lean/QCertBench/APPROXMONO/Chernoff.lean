import QCertBench.APPROXMONO.Bridge

/-!
# APPROXMONO: the Chernoff bound (`SV14` Theorem 3.2)

The source cites this bound; rule 4 makes us prove it. Mathlib's Hoeffding bound (block `hoeffding`):
* `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`: a mean-zero variable in `[−1, 1]` is sub-Gaussian
  with parameter `1`;
* `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`: a sum of independent sub-Gaussian variables.
-/

namespace QCertBench.APPROXMONO

open MeasureTheory ProbabilityTheory

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {s : ℕ}
  {Y : Fin s → Ω → ℤ}

/-- A sign has mean zero. -/
theorem IsSignFamily.integral_eq_zero (h : IsSignFamily P Y) (i : Fin s) :
    ∫ ω, (Y i ω : ℝ) ∂P = 0 := by
  have hm1 : MeasurableSet {ω | Y i ω = 1} := h.measurable i (MeasurableSet.singleton (1 : ℤ))
  have hm2 : MeasurableSet {ω | Y i ω = -1} := h.measurable i (MeasurableSet.singleton (-1 : ℤ))
  have hae : (fun ω => (Y i ω : ℝ)) =ᵐ[P]
      fun ω => {ω | Y i ω = 1}.indicator (1 : Ω → ℝ) ω - {ω | Y i ω = -1}.indicator (1 : Ω → ℝ) ω := by
    filter_upwards [h.ae_sign] with ω hω
    rcases hω i with hi | hi <;> simp [hi]
  have i1 : Integrable ({ω | Y i ω = 1}.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hm1
  have i2 : Integrable ({ω | Y i ω = -1}.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hm2
  rw [integral_congr_ae hae, integral_sub i1 i2, integral_indicator_one hm1,
    integral_indicator_one hm2, h.prob_one i, h.prob_neg_one i, sub_self]

/-- **`SV14` Theorem 3.2, the bound**, from Mathlib's Hoeffding bound. It also holds at `s = 0`, where
Lean's `x / 0 = 0` makes the right side `1`. -/
theorem IsSignFamily.prob_ge_le (h : IsSignFamily P Y) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | a ≤ (sumY Y ω : ℝ)} ≤ Real.exp (-a ^ 2 / (2 * s)) := by
  let Z : Fin s → Ω → ℝ := fun i ω => (Y i ω : ℝ)
  have hZind : iIndepFun Z P :=
    h.indep.comp (fun _ z => (z : ℝ)) fun _ => measurable_of_countable _
  have hZm : ∀ i, Measurable (Z i) := fun i => (measurable_of_countable _).comp (h.measurable i)
  have hZsub : ∀ i ∈ (Finset.univ : Finset (Fin s)), HasSubgaussianMGF (Z i) 1 P := by
    intro i _
    have hb : ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (-1 : ℝ) 1 := by
      filter_upwards [h.ae_sign] with ω hω
      rcases hω i with hi | hi <;> simp [Z, hi]
    have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hZm i).aemeasurable hb
      (h.integral_eq_zero i)
    have hc : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : NNReal) = 1 := by
      have h2 : ‖(1 : ℝ) - (-1)‖₊ = 2 := by
        rw [show (1 : ℝ) - (-1) = 2 by norm_num]; simp
      rw [h2]; norm_num
    rwa [hc] at hsub
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZind hZsub ha
  have hsum : ((∑ _i ∈ (Finset.univ : Finset (Fin s)), (1 : NNReal) : NNReal) : ℝ) = s := by
    simp
  rw [hsum] at hH
  refine le_of_eq_of_le ?_ hH
  congr 1
  ext ω
  simp [sumY, Z]

/-- **`SV14` Theorem 3.2, the equality:** by flipping every sign. -/
theorem IsSignFamily.prob_ge_eq_prob_le (h : IsSignFamily P Y) (a : ℝ) :
    P.real {ω | a ≤ (sumY Y ω : ℝ)} = P.real {ω | (sumY Y ω : ℝ) ≤ -a} := by
  classical
  rw [h.prob_eq (fun z => a ≤ (z : ℝ)), h.prob_eq (fun z => (z : ℝ) ≤ -a)]
  congr 1
  rw [← (flipEquiv s).sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [show patternSum ((flipEquiv s) σ) = -patternSum σ from patternSum_not σ]
  push_cast
  simp only [le_neg]

/-- **The tail bound** of the first display in the proof of Theorem 3.3:
`P[|D_s| > d] ≤ 2e^{−d²/2s}`. -/
theorem IsSignFamily.prob_abs_gt_le (h : IsSignFamily P Y) (d : ℕ) :
    P.real {ω | (d : ℤ) < |sumY Y ω|} ≤ 2 * Real.exp (-(d : ℝ) ^ 2 / (2 * s)) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsub : {ω | (d : ℤ) < |sumY Y ω|} ⊆
      {ω | (d : ℝ) ≤ (sumY Y ω : ℝ)} ∪ {ω | (sumY Y ω : ℝ) ≤ -(d : ℝ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases lt_abs.1 hω with h1 | h1
    · left; exact_mod_cast h1.le
    · right
      have : sumY Y ω ≤ -(d : ℤ) := by omega
      exact_mod_cast this
  calc P.real {ω | (d : ℤ) < |sumY Y ω|}
      ≤ P.real ({ω | (d : ℝ) ≤ (sumY Y ω : ℝ)} ∪ {ω | (sumY Y ω : ℝ) ≤ -(d : ℝ)}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | (d : ℝ) ≤ (sumY Y ω : ℝ)} + P.real {ω | (sumY Y ω : ℝ) ≤ -(d : ℝ)} :=
        measureReal_union_le _ _
    _ = 2 * P.real {ω | (d : ℝ) ≤ (sumY Y ω : ℝ)} := by
        rw [← h.prob_ge_eq_prob_le]; ring
    _ ≤ 2 * Real.exp (-(d : ℝ) ^ 2 / (2 * s)) := by
        have := h.prob_ge_le hd
        linarith

end

end QCertBench.APPROXMONO
