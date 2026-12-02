import Mathlib

/-!
# BACKTRACK: Hoeffding's bound for the count of accepting rounds

The "Chernoff bound" of the proof of Lemma 6 (p. 8). As in item MEDIAN (`MEDIAN.prob_half_far_le`, the
threshold `1/2`), Mathlib's Hoeffding bound (block `hoeffding`) does it, here with any threshold `a`:
* `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` (sums of independent sub-Gaussian variables);
* `hasSubgaussianMGF_of_mem_Icc` (Hoeffding's lemma: a centered variable in `[0, 1]` is sub-Gaussian
  with parameter `1/4`).
-/

namespace QCertBench.BACKTRACK

open MeasureTheory ProbabilityTheory
open scoped Classical

/-- If `t > 0` independent runs each land in `S` with probability at most `p ≤ a`, then a fraction at
least `a` of them land in `S` with probability at most `exp(−2t(a − p)²)`. -/
theorem prob_frac_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {t : ℕ} (ht : 0 < t) {α : Type*} [MeasurableSpace α] (X : Fin t → Ω → α) {S : Set α}
    (hS : MeasurableSet S) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) {p a : ℝ}
    (hpa : p ≤ a) (hfail : ∀ i, P.real {ω | X i ω ∈ S} ≤ p) :
    P.real {ω | a * t ≤ ((Finset.univ.filter fun i => X i ω ∈ S).card : ℝ)} ≤
      Real.exp (-2 * t * (a - p) ^ 2) := by
  classical
  -- the indicator of run `i` landing in `S`, and its mean
  let f : α → ℝ := S.indicator 1
  have hf : Measurable f := measurable_one.indicator hS
  let Y : Fin t → Ω → ℝ := fun i ω => f (X i ω)
  have hY : ∀ i, Measurable (Y i) := fun i => hf.comp (hX i)
  have hY01 : ∀ i ω, Y i ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro i ω
    by_cases h : X i ω ∈ S <;> simp [Y, f, h]
  have hmean : ∀ i, ∫ ω, Y i ω ∂P = P.real {ω | X i ω ∈ S} := by
    intro i
    have hYi : Y i = (X i ⁻¹' S).indicator 1 := by
      ext ω
      by_cases h : X i ω ∈ S <;> simp [Y, f, h]
    rw [hYi, integral_indicator_one ((hX i) hS)]
    rfl
  -- the centered indicators are independent and sub-Gaussian with parameter `1/4`
  let Z : Fin t → Ω → ℝ := fun i ω => Y i ω - ∫ ω', Y i ω' ∂P
  have hZind : iIndepFun Z P :=
    hind.comp (fun i y => f y - ∫ ω', Y i ω' ∂P) (fun i => hf.sub measurable_const)
  have hZsub : ∀ i ∈ (Finset.univ : Finset (Fin t)), HasSubgaussianMGF (Z i) (1 / 4) P := by
    intro i _
    have h := hasSubgaussianMGF_of_mem_Icc (μ := P) (a := 0) (b := 1) (hY i).aemeasurable
      (ae_of_all _ (hY01 i))
    have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) = 1 / 4 := by
      rw [sub_zero, nnnorm_one]; norm_num
    rwa [hc] at h
  -- Hoeffding with deviation `t(a − p)`
  have hs : (0 : ℝ) ≤ t * (a - p) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZind hZsub hs
  have hsum : ((∑ _i ∈ (Finset.univ : Finset (Fin t)), (1 / 4 : NNReal) : NNReal) : ℝ) =
      t / 4 := by
    simp [Finset.sum_const, Finset.card_univ]; ring
  have htne : (t : ℝ) ≠ 0 := by positivity
  have hexp : -(t * (a - p)) ^ 2 / (2 * (t / 4)) = -2 * t * (a - p) ^ 2 := by
    field_simp; ring
  rw [hsum, hexp] at hH
  refine le_trans (measureReal_mono ?_) hH
  -- if a fraction `a` of the runs land in `S`, the centered sum is at least `ta − tp`
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  have hsumY : ∑ i, Y i ω = ((Finset.univ.filter fun i => X i ω ∈ S).card : ℝ) := by
    have : ∀ i, Y i ω = if X i ω ∈ S then 1 else 0 := by
      intro i
      by_cases h : X i ω ∈ S <;> simp [Y, f, h]
    simp only [this]
    rw [Finset.sum_boole]
  have hsumP : ∑ i, ∫ ω', Y i ω' ∂P ≤ t * p := by
    calc ∑ i, ∫ ω', Y i ω' ∂P ≤ ∑ _i : Fin t, p :=
          Finset.sum_le_sum fun i _ => (hmean i).le.trans (hfail i)
      _ = t * p := by simp
  simp only [Z, Finset.sum_sub_distrib]
  rw [hsumY]
  linarith

end QCertBench.BACKTRACK
