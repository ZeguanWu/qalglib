import QCertBench.MINFIND.Lemma1
import QCertBench.MINFIND.Sums

/-!
# MINFIND: DH Lemma 2

The mean of `timeToMin` is the sum over the items `y` that are not the minimum of
`P(y is ever the threshold) · (lg N + the search's mean iterations)` (`lintegral_timeToMin_le`).
Lemma 1 gives `1/rank y`, `SearchFacts` bounds the search by `searchBound N t`, and the ranks of
these items are `2, …, N` (`sum_nonmin_eq`). `Sums.lean` bounds the result by
`(45/4)√N + (7/10) lg² N` (`lemma2_proof`).
-/

namespace QCertBench.MINFIND

open QCertBench.BBHTAVG MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

variable {N : ℕ} {α : Type*} [LinearOrder α] {T : Fin N → α} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {draw : ℕ → Ω → Draw N}

/-- The time of pass `k` if its threshold is `y`. -/
def passTimeAt (T : Fin N → α) (draw : ℕ → Ω → Draw N) (k : ℕ) (y : Fin N) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.logb 2 N) + searchIterations (marked T y) ((draw (k + 1) ω).2 y)

/-- `timeToMin`, pass by pass and threshold by threshold. -/
theorem timeToMin_eq (ω : Ω) :
    timeToMin T draw ω = ∑' k, ∑ y : Fin N, if (marked T y).Nonempty then
      {ω | threshold T draw k ω = some y}.indicator (passTimeAt T draw k y) ω else 0 := by
  classical
  unfold timeToMin
  refine tsum_congr fun k => ?_
  rcases h : threshold T draw k ω with _ | y₀
  · symm
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs
    · exact Set.indicator_of_notMem (by simp [h]) _
    · rfl
  · rw [Finset.sum_eq_single y₀]
    · show (if (marked T y₀).Nonempty then passTime T draw k ω else 0) = _
      split_ifs with hy
      · rw [Set.indicator_of_mem (by simp [h]), passTime, h]
        rfl
      · rfl
    · intro y _ hy
      split_ifs
      · exact Set.indicator_of_notMem (by simp [h]; exact fun he => hy he.symm) _
      · rfl
    · simp

theorem measurable_passTimeAt (hrun : IsRun T P draw) (k : ℕ) (y : Fin N) :
    Measurable (passTimeAt T draw k y) :=
  measurable_const.add ((measurable_searchIterations _).comp
    ((measurable_pi_apply y).comp (measurable_snd.comp (hrun.measurable (k + 1)))))

theorem searchBound_nonneg (N t : ℕ) : 0 ≤ searchBound N t := by
  unfold searchBound
  split_ifs <;> positivity

/-- The mean time of pass `k` with threshold `y`, a non-minimal item. -/
theorem lintegral_pass_le [IsProbabilityMeasure P] (hrun : IsRun T P draw) (k : ℕ) (y : Fin N)
    (hy : (marked T y).Nonempty) :
    ∫⁻ ω, {ω | threshold T draw k ω = some y}.indicator (passTimeAt T draw k y) ω ∂P ≤
      P {ω | threshold T draw k ω = some y} *
        (ENNReal.ofReal (Real.logb 2 N) +
          ENNReal.ofReal (searchBound N (marked T y).card)) := by
  set S := {ω | threshold T draw k ω = some y} with hS
  have hSm : MeasurableSet S := measurableSet_threshold' hrun k _
  have e : S.indicator (passTimeAt T draw k y) = fun ω =>
      S.indicator (fun _ => ENNReal.ofReal (Real.logb 2 N)) ω +
        (Set.univ ∩ S).indicator (fun _ => (1 : ℝ≥0∞)) ω *
          searchIterations (marked T y) ((draw (k + 1) ω).2 y) := by
    funext ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω,
        Set.indicator_of_mem (Set.mem_inter (Set.mem_univ ω) hω), one_mul]
      rfl
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω,
        Set.indicator_of_notMem (fun h => hω h.2), zero_mul, zero_add]
  rw [e, lintegral_add_left (measurable_const.indicator hSm), lintegral_indicator_const hSm,
    lintegral_step hrun (@MeasurableSet.univ _ (hist draw k)) y, Set.univ_inter, mul_comm, mul_add]
  refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
  exact ((searchFacts_proof N (marked T y) Ω P _ (searchRun hrun k y)).2.1 hy).2

/-- **Each item is the threshold in at most one pass**, so the probabilities over the passes add
up to the probability that it is ever chosen: `1/rank`. -/
theorem tsum_measure_threshold [IsProbabilityMeasure P] (hrun : IsRun T P draw)
    (hT : Function.Injective T) (y : Fin N) :
    ∑' k, P {ω | threshold T draw k ω = some y} = ((rank T y : ℝ≥0∞))⁻¹ := by
  have hdisj : Pairwise (Function.onFun Disjoint fun k => {ω | threshold T draw k ω = some y}) := by
    intro k k' hkk
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    rcases lt_or_gt_of_ne hkk with hlt | hlt
    · exact lt_irrefl _ (threshold_lt hlt h1 h2)
    · exact lt_irrefl _ (threshold_lt hlt h2 h1)
  rw [← measure_iUnion hdisj fun k => measurableSet_threshold' hrun k _, ← lemma1_init hrun hT y]
  congr 1
  ext ω
  simp

/-- The mean of `timeToMin`, as a sum over the non-minimal items. -/
theorem lintegral_timeToMin_le [IsProbabilityMeasure P] (hrun : IsRun T P draw)
    (hT : Function.Injective T) :
    ∫⁻ ω, timeToMin T draw ω ∂P ≤
      ∑ y : Fin N, if (marked T y).Nonempty then
        ((rank T y : ℝ≥0∞))⁻¹ * (ENNReal.ofReal (Real.logb 2 N) +
          ENNReal.ofReal (searchBound N (marked T y).card)) else 0 := by
  classical
  simp_rw [timeToMin_eq]
  have hmeas : ∀ k (y : Fin N), Measurable fun ω => if (marked T y).Nonempty then
      {ω | threshold T draw k ω = some y}.indicator (passTimeAt T draw k y) ω else 0 :=
    fun k y => by
      split_ifs
      · exact (measurable_passTimeAt hrun k y).indicator (measurableSet_threshold' hrun k _)
      · exact measurable_const
  rw [lintegral_tsum fun k => (Finset.measurable_sum _ fun y _ => hmeas k y).aemeasurable]
  simp_rw [lintegral_finsetSum _ fun y _ => hmeas _ y]
  rw [Summable.tsum_finsetSum fun y _ => ENNReal.summable]
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with hy
  · calc ∑' k, ∫⁻ ω, {ω | threshold T draw k ω = some y}.indicator (passTimeAt T draw k y) ω ∂P
        ≤ ∑' k, P {ω | threshold T draw k ω = some y} *
            (ENNReal.ofReal (Real.logb 2 N) + ENNReal.ofReal (searchBound N (marked T y).card)) :=
          ENNReal.tsum_le_tsum fun k => lintegral_pass_le hrun k y hy
      _ = _ := by rw [ENNReal.tsum_mul_right, tsum_measure_threshold hrun hT y]
  · simp

/-! ## Reindexing by rank -/

theorem image_card_marked (hT : Function.Injective T) :
    Finset.univ.image (fun y => (marked T y).card) = Finset.range N := by
  have hinj : Function.Injective fun y => (marked T y).card := fun a b h =>
    rank_injective hT (by simp only [rank]; exact congrArg (· + 1) h)
  refine Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_
  · obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 ht
    have := rank_mem_Icc (T := T) y
    simp only [Finset.mem_Icc, rank] at this
    simp only [Finset.mem_range]
    omega
  · rw [Finset.card_image_of_injective _ hinj]
    simp

/-- The non-minimal items have `t = 1, …, N − 1` items below them, once each. -/
theorem sum_nonmin_eq (hT : Function.Injective T) (g : ℕ → ℝ) :
    ∑ y : Fin N, (if (marked T y).Nonempty then g (marked T y).card else 0) =
      ∑ t ∈ Finset.Ico 1 N, g t := by
  classical
  have hinj : Set.InjOn (fun y => (marked T y).card) (Finset.univ : Finset (Fin N)) :=
    fun a _ b _ h => rank_injective hT (by simp only [rank]; exact congrArg (· + 1) h)
  have e : ∀ y : Fin N, (if (marked T y).Nonempty then g (marked T y).card else 0) =
      (fun t => if 1 ≤ t then g t else 0) ((marked T y).card) := fun y => by
    simp only [Finset.one_le_card]
  simp_rw [e]
  rw [← Finset.sum_image (f := fun t => if 1 ≤ t then g t else 0) hinj, image_card_marked hT,
    ← Finset.sum_filter]
  congr 1
  ext t
  simp [Finset.mem_Ico, and_comm]

/-- **DH Lemma 2.** -/
theorem lemma2_proof : Lemma2.{u} := by
  intro N α _ T hT Ω _ P _ draw hrun
  classical
  have hN : 0 < N := by
    by_contra h
    have h0 : N = 0 := by omega
    subst h0
    obtain ⟨ω⟩ : Nonempty Ω := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have := measure_univ (μ := P)
      rw [Set.univ_eq_empty_iff.mpr hne, measure_empty] at this
      exact zero_ne_one this
    exact (draw 0 ω).1.elim0
  have hlg : 0 ≤ Real.logb 2 N := Real.logb_nonneg one_lt_two (by exact_mod_cast hN)
  refine (lintegral_timeToMin_le hrun hT).trans ?_
  have hEq : (∑ y : Fin N, if (marked T y).Nonempty then
        ((rank T y : ℝ≥0∞))⁻¹ * (ENNReal.ofReal (Real.logb 2 N) +
          ENNReal.ofReal (searchBound N (marked T y).card)) else 0) =
      ENNReal.ofReal (∑ t ∈ Finset.Ico 1 N,
        (Real.logb 2 N + searchBound N t) / ((t : ℝ) + 1)) := by
    rw [← sum_nonmin_eq hT (fun t => (Real.logb 2 N + searchBound N t) / ((t : ℝ) + 1)),
      ENNReal.ofReal_sum_of_nonneg fun y _ => by
        split_ifs
        · exact div_nonneg (add_nonneg hlg (searchBound_nonneg _ _)) (by positivity)
        · exact le_rfl]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · have hc : ((rank T y : ℝ≥0∞))⁻¹ =
          ENNReal.ofReal (1 / (((marked T y).card : ℝ) + 1)) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
        congr 1
        rw [show ((marked T y).card : ℝ) + 1 = ((rank T y : ℕ) : ℝ) by simp [rank]]
        exact (ENNReal.ofReal_natCast _).symm
      rw [hc, ← ENNReal.ofReal_add hlg (searchBound_nonneg _ _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    · simp
  rw [hEq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsplit : ∑ t ∈ Finset.Ico 1 N, (Real.logb 2 N + searchBound N t) / ((t : ℝ) + 1) =
      Real.logb 2 N * ∑ t ∈ Finset.Ico 1 N, 1 / ((t : ℝ) + 1) +
        ∑ t ∈ Finset.Ico 1 N, searchBound N t / ((t : ℝ) + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    field_simp
  rw [hsplit]
  have h1 := mul_le_mul_of_nonneg_left (sum_inv_succ_le_log N) hlg
  have h2 := lg_mul_log_le N
  have h3 := sum_searchBound_le N
  linarith

end

end QCertBench.MINFIND
