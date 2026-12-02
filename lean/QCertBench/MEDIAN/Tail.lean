import QCertBench.MEDIAN.Statement

/-!
# MEDIAN: Hoeffding bound for the number of failed runs

The second step of the proof of JVV Lemma 6.1 (p. 182). JVV bound the binomial tail with a
Chernoff bound for `γ = 1/4`. Here Mathlib's Hoeffding bound (block `hoeffding`) does it for any
`γ ≤ 1/2`, applied to the centered failure indicators of the runs:
* `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` (sums of independent sub-Gaussian
  variables);
* `hasSubgaussianMGF_of_mem_Icc` (Hoeffding's lemma: a variable in `[0, 1]`, centered, is
  sub-Gaussian with parameter `1/4`).
-/

namespace QCertBench.MEDIAN

open MeasureTheory ProbabilityTheory

/-- The set of outputs more than `ε` from `μ` is measurable. -/
theorem measurableSet_far (μ ε : ℝ) : MeasurableSet {y : ℝ | ε < |y - μ|} :=
  measurableSet_lt measurable_const (by fun_prop)

/-- If `t > 0` independent runs each fail with probability at most `γ ≤ 1/2`, then at least half
of them fail with probability at most `exp(-2t(1/2 - γ)²)`. -/
theorem prob_half_far_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {t : ℕ} (ht : 0 < t) (X : Fin t → Ω → ℝ) (μ ε γ : ℝ)
    (hγ : γ ≤ 1 / 2) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hfail : ∀ i, P.real {ω | ε < |X i ω - μ|} ≤ γ) :
    P.real {ω | t ≤ 2 * (Finset.univ.filter fun i => ε < |X i ω - μ|).card} ≤
      Real.exp (-2 * t * (1 / 2 - γ) ^ 2) := by
  have hS := measurableSet_far μ ε
  -- the failure indicator of run `i`, and its mean `P(run i fails)`
  let Y : Fin t → Ω → ℝ := fun i ω => if ε < |X i ω - μ| then 1 else 0
  have hY : ∀ i, Measurable (Y i) := fun i =>
    (Measurable.ite hS measurable_const measurable_const).comp (hX i)
  have hY01 : ∀ i ω, Y i ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro i ω
    by_cases h : ε < |X i ω - μ| <;> simp [Y, h]
  have hmean : ∀ i, ∫ ω, Y i ω ∂P = P.real {ω | ε < |X i ω - μ|} := by
    intro i
    have hYi : Y i = (X i ⁻¹' {y | ε < |y - μ|}).indicator 1 := by
      ext ω
      by_cases h : ε < |X i ω - μ| <;> simp [Y, h]
    rw [hYi, integral_indicator_one ((hX i) hS)]
    rfl
  -- the centered indicators are independent and sub-Gaussian with parameter `1/4`
  let Z : Fin t → Ω → ℝ := fun i ω => Y i ω - ∫ ω', Y i ω' ∂P
  have hZind : iIndepFun Z P :=
    hind.comp (fun i y => (if ε < |y - μ| then (1 : ℝ) else 0) - ∫ ω', Y i ω' ∂P)
      (fun i => (Measurable.ite hS measurable_const measurable_const).sub measurable_const)
  have hZsub : ∀ i ∈ (Finset.univ : Finset (Fin t)), HasSubgaussianMGF (Z i) (1 / 4) P := by
    intro i _
    have h := hasSubgaussianMGF_of_mem_Icc (μ := P) (a := 0) (b := 1) (hY i).aemeasurable
      (ae_of_all _ (hY01 i))
    have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) = 1 / 4 := by
      rw [sub_zero, nnnorm_one]; norm_num
    rwa [hc] at h
  -- Hoeffding with deviation `s = t(1/2 - γ)`
  have hs : (0 : ℝ) ≤ t * (1 / 2 - γ) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZind hZsub hs
  have hsum : ((∑ _i ∈ (Finset.univ : Finset (Fin t)), (1 / 4 : NNReal) : NNReal) : ℝ) =
      t / 4 := by
    simp [Finset.sum_const, Finset.card_univ]; ring
  have htne : (t : ℝ) ≠ 0 := by positivity
  have hexp : -(t * (1 / 2 - γ)) ^ 2 / (2 * (t / 4)) = -2 * t * (1 / 2 - γ) ^ 2 := by
    field_simp; ring
  rw [hsum, hexp] at hH
  refine le_trans (measureReal_mono ?_) hH
  -- if at least half the runs fail, the centered sum is at least `t/2 - tγ`
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsumY : ∑ i, Y i ω = ((Finset.univ.filter fun i => ε < |X i ω - μ|).card : ℝ) := by
    simp only [Y]
    rw [Finset.sum_boole]
  have hsumP : ∑ i, ∫ ω', Y i ω' ∂P ≤ t * γ := by
    calc ∑ i, ∫ ω', Y i ω' ∂P ≤ ∑ _i : Fin t, γ :=
          Finset.sum_le_sum fun i _ => (hmean i).le.trans (hfail i)
      _ = t * γ := by simp
  have hcard : (t : ℝ) ≤ 2 * ((Finset.univ.filter fun i => ε < |X i ω - μ|).card : ℝ) := by
    exact_mod_cast hω
  simp only [Z, Finset.sum_sub_distrib]
  rw [hsumY]
  linarith

end QCertBench.MEDIAN
