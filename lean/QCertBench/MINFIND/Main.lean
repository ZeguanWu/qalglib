import QCertBench.MINFIND.Lemma2

/-!
# MINFIND: main theorem

* `elapsed_eq_timeToMin`: once the threshold is the minimum (pass `K`), the time so far is
  `timeToMin`.
* `half_le_measure_lt_cutoff`: **Markov's inequality** (block `tailbounds`, Mathlib's
  `meas_ge_le_lintegral_div`) and Lemma 2 give `P(timeToMin < 2m₀) ≥ 1/2`.
* `afterCutoff_proof`: DH's sentence after Lemma 2.
* `theorem1_proof`: Theorem 1 for `N ≥ 2`. The time-out fires almost surely, because the search
  for a threshold that is the minimum runs forever (`SearchFacts`); if `timeToMin < 2m₀`, it fires
  in the pass whose threshold is the minimum, so the algorithm returns it; and the running time is
  at most the cut-off plus one step, which is `O(√N)` (`cutoff_le`).
* `statement : Statement`.
-/

namespace QCertBench.MINFIND

open QCertBench.BBHTAVG MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

variable {N : ℕ} {α : Type} [LinearOrder α] {T : Fin N → α} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {draw : ℕ → Ω → Draw N}

theorem marked_eq_empty_of_min {x : Fin N} (hx : ∀ j, T x ≤ T j) : marked T x = ∅ := by
  ext j
  simp only [marked, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_lt]
  exact hx j

/-- **Once the threshold is the minimum, the time so far is `timeToMin`.** -/
theorem elapsed_eq_timeToMin {K : ℕ} {ω : Ω} {x : Fin N} (hK : threshold T draw K ω = some x)
    (hx : ∀ j, T x ≤ T j) : elapsed T draw K ω = timeToMin T draw ω := by
  classical
  unfold timeToMin elapsed
  rw [tsum_eq_sum (s := Finset.range K)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkK := Finset.mem_range.1 hk
    obtain ⟨y, hy⟩ := threshold_isSome_of_le (T := T) (draw := draw) hkK.le hK
    have hlt := threshold_lt hkK hy hK
    have hne : (marked T y).Nonempty := ⟨x, mem_marked.2 hlt⟩
    rw [hy]
    exact (if_pos hne).symm
  · intro k hk
    have hkK : K ≤ k := by simpa using hk
    rcases Nat.eq_or_lt_of_le hkK with he | hlt
    · subst he
      rw [hK]
      exact if_neg (by rw [marked_eq_empty_of_min hx]; simp)
    · have hnone : threshold T draw k ω = none :=
        threshold_none_of_le (threshold_succ_of_empty hK (marked_eq_empty_of_min hx)) hlt
      rw [hnone]

theorem measurable_timeToMin (hrun : IsRun T P draw) : Measurable (timeToMin T draw) := by
  classical
  have : timeToMin T draw = fun ω => ∑' k, ∑ y : Fin N, if (marked T y).Nonempty then
      {ω | threshold T draw k ω = some y}.indicator (passTimeAt T draw k y) ω else 0 :=
    funext timeToMin_eq
  rw [this]
  refine Measurable.ennreal_tsum fun k => Finset.measurable_sum _ fun y _ => ?_
  split_ifs
  · exact (measurable_passTimeAt hrun k y).indicator (measurableSet_threshold' hrun k _)
  · exact measurable_const

theorem pos_of_run [IsProbabilityMeasure P] (hrun : IsRun T P draw) : 0 < N := by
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

theorem cutoff_pos (hN : 0 < N) : 0 < cutoff N := by
  have h1 : (1 : ℝ) ≤ Real.sqrt N := one_le_sqrt_of_pos hN
  unfold cutoff
  nlinarith [sq_nonneg (Real.logb 2 N)]

/-- **Markov's inequality with Lemma 2**: `timeToMin < 2m₀` with probability at least `1/2`. -/
theorem half_le_measure_lt_cutoff [IsProbabilityMeasure P] (hrun : IsRun T P draw)
    (hT : Function.Injective T) :
    1 / 2 ≤ P {ω | timeToMin T draw ω < ENNReal.ofReal (cutoff N)} := by
  have hN := pos_of_run hrun
  have hC := cutoff_pos hN
  set m0 := 45 / 4 * Real.sqrt N + 7 / 10 * Real.logb 2 N ^ 2 with hm0
  have hm0pos : 0 < m0 := by rw [Sanity.cutoff_eq_two_m0] at hC; linarith
  have hE : ∫⁻ ω, timeToMin T draw ω ∂P ≤ ENNReal.ofReal m0 :=
    lemma2_proof N α T hT Ω P draw hrun
  have hmarkov := meas_ge_le_lintegral_div (μ := P) (measurable_timeToMin hrun).aemeasurable
    (ε := ENNReal.ofReal (cutoff N)) (ENNReal.ofReal_pos.2 hC).ne' ENNReal.ofReal_ne_top
  have hhalf : (∫⁻ ω, timeToMin T draw ω ∂P) / ENNReal.ofReal (cutoff N) ≤ 2⁻¹ := by
    calc (∫⁻ ω, timeToMin T draw ω ∂P) / ENNReal.ofReal (cutoff N)
        ≤ ENNReal.ofReal m0 / ENNReal.ofReal (cutoff N) := ENNReal.div_le_div_right hE _
      _ = 2⁻¹ := by
        rw [← ENNReal.ofReal_div_of_pos hC, Sanity.cutoff_eq_two_m0, ← hm0,
          show m0 / (2 * m0) = 2⁻¹ by field_simp, ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat]
  have hset : {ω | timeToMin T draw ω < ENNReal.ofReal (cutoff N)} =
      {ω | ENNReal.ofReal (cutoff N) ≤ timeToMin T draw ω}ᶜ := by
    ext ω
    simp
  rw [hset, prob_compl_eq_one_sub (measurableSet_le measurable_const (measurable_timeToMin hrun)),
    one_div, ← ENNReal.one_sub_inv_two]
  exact tsub_le_tsub_left (hmarkov.trans hhalf) 1

/-- The minimum is reached almost surely (Lemma 1 at rank `1`). -/
theorem ae_reach_min [IsProbabilityMeasure P] (hrun : IsRun T P draw)
    (hT : Function.Injective T) {x : Fin N} (hx : ∀ j, T x ≤ T j) :
    P {ω | ∃ k, threshold T draw k ω = some x}ᶜ = 0 := by
  have hm : MeasurableSet {ω | ∃ k, threshold T draw k ω = some x} := by
    have : {ω | ∃ k, threshold T draw k ω = some x} =
        ⋃ k, {ω | threshold T draw k ω = some x} := by
      ext ω
      simp
    rw [this]
    exact MeasurableSet.iUnion fun k => measurableSet_threshold' hrun k _
  rw [prob_compl_eq_one_sub hm, lemma1_init hrun hT x]
  simp [rank, marked_eq_empty_of_min hx]

theorem exists_min (hN : 0 < N) (T : Fin N → α) : ∃ x : Fin N, ∀ j, T x ≤ T j := by
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ T
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  exact ⟨x, fun j => hx j (Finset.mem_univ j)⟩

/-- **DH's sentence after Lemma 2.** -/
theorem afterCutoff_proof : AfterCutoff.{u} := by
  intro N α _ T hT Ω _ P _ draw hrun
  obtain ⟨x, hx⟩ := exists_min (pos_of_run hrun) T
  calc (1 / 2 : ℝ≥0∞) ≤ P {ω | timeToMin T draw ω < ENNReal.ofReal (cutoff N)} :=
        half_le_measure_lt_cutoff hrun hT
    _ = P ({ω | timeToMin T draw ω < ENNReal.ofReal (cutoff N)} ∩
          {ω | ∃ k, threshold T draw k ω = some x}) :=
        (measure_inter_conull (ae_reach_min hrun hT hx)).symm
    _ ≤ _ := by
        refine measure_mono fun ω ⟨h1, k, hk⟩ => ⟨k, x, hk, hx, ?_⟩
        rw [elapsed_eq_timeToMin hk hx]
        exact (show timeToMin T draw ω < ENNReal.ofReal (cutoff N) from h1).le

/-! ## Theorem 1 -/

theorem elapsed_mono {k k' : ℕ} (h : k ≤ k') (ω : Ω) :
    elapsed T draw k ω ≤ elapsed T draw k' ω :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

theorem elapsed_succ (k : ℕ) (ω : Ω) :
    elapsed T draw (k + 1) ω = elapsed T draw k ω + passTime T draw k ω :=
  Finset.sum_range_succ _ _

/-- What `interruptPass` gives: the pass is run, it ends after `C`, and it starts by time `C`. -/
theorem interruptPass_spec {C : ℝ} (hC : 0 ≤ C) {ω : Ω} {k : ℕ}
    (h : interruptPass T draw C ω = some k) :
    (threshold T draw k ω).isSome ∧ ENNReal.ofReal C < elapsed T draw (k + 1) ω ∧
      elapsed T draw k ω ≤ ENNReal.ofReal C := by
  classical
  unfold interruptPass at h
  split_ifs at h with hex
  obtain rfl := Option.some.inj h
  refine ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0]
    simp [elapsed]
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push Not at hmin
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hex).1
    obtain ⟨y', hy'⟩ := threshold_isSome_of_le (T := T) (draw := draw)
      (show Nat.find hex - 1 ≤ Nat.find hex by omega) hy
    have := hmin (by rw [hy']; rfl)
    rwa [Nat.sub_add_cancel h0] at this

/-- **The running time** is at most the cut-off plus one step: `C + lg N + 1`. -/
theorem runningTime_le {C : ℝ} (hC : 0 ≤ C) (hN : 0 < N) {ω : Ω} {k : ℕ}
    (h : interruptPass T draw C ω = some k) :
    runningTime T draw C ω ≤ C + Real.logb 2 N + 1 := by
  obtain ⟨_, _, hle⟩ := interruptPass_spec hC h
  have hτ : (elapsed T draw k ω).toReal ≤ C := ENNReal.toReal_le_of_le_ofReal hC hle
  have hlg : 0 ≤ Real.logb 2 N := Real.logb_nonneg one_lt_two (by exact_mod_cast hN)
  unfold runningTime
  rw [h]
  dsimp only
  split_ifs with hlt
  · linarith
  · push Not at hlt
    have := Nat.floor_le (sub_nonneg.2 hlt)
    linarith

/-- `lg² N ≤ 34 √N`, from `ln x ≤ 4 x^(1/4)`. -/
theorem logb_sq_le (hN : 1 ≤ N) : Real.logb 2 N ^ 2 ≤ 34 * Real.sqrt N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog := Real.log_le_rpow_div (x := (N : ℝ)) (by linarith) (ε := 1 / 4) (by norm_num)
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN'
  have hq : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hlogsq : Real.log N ^ 2 ≤ 16 * Real.sqrt N := by
    have h1 : Real.log N ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      rw [div_eq_mul_inv] at hlog
      norm_num at hlog
      linarith
    calc Real.log N ^ 2 ≤ (4 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog0 h1 2
      _ = 16 * Real.sqrt N := by rw [mul_pow, hq]; norm_num
  have hl2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hl2sq : (0.4761 : ℝ) < Real.log 2 ^ 2 := by nlinarith
  rw [Real.logb, div_pow, div_le_iff₀ (by positivity)]
  have hs : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  nlinarith

/-- **The cut-off plus one step is `O(√N)`**: at most `120 √N` for `N ≥ 1`. -/
theorem cutoff_le (hN : 1 ≤ N) : cutoff N + Real.logb 2 N + 1 ≤ 120 * Real.sqrt N := by
  have h1 : (1 : ℝ) ≤ Real.sqrt N := one_le_sqrt_of_pos (by omega)
  have h2 := logb_sq_le hN
  have h3 : Real.logb 2 N ≤ Real.logb 2 N ^ 2 + 1 := by nlinarith [sq_nonneg (Real.logb 2 N - 1)]
  unfold cutoff
  nlinarith

/-- **DH Theorem 1**, for `N ≥ 2`. -/
theorem theorem1_proof : Theorem1.{u} := by
  refine ⟨120, fun N hN2 α _ T hT Ω _ P _ draw hrun obs => ?_⟩
  have hN : 0 < N := by omega
  have hC := cutoff_pos hN
  obtain ⟨x, hx⟩ := exists_min hN T
  -- Almost surely, every search for the minimum's threshold runs forever.
  have hforever : ∀ᵐ ω ∂P, ∀ k, searchIterations (marked T x) ((draw (k + 1) ω).2 x) = ⊤ := by
    rw [ae_all_iff]
    intro k
    have h := (searchFacts_proof N (marked T x) Ω P _ (searchRun hrun k x)).2.2
      (marked_eq_empty_of_min hx)
    exact h.2 hN2
  have hreach : ∀ᵐ ω ∂P, ∃ k, threshold T draw k ω = some x := by
    rw [ae_iff]
    exact ae_reach_min hrun hT hx
  -- On these events, the run is interrupted in the pass whose threshold is the minimum.
  have hint : ∀ ω, (∀ k, searchIterations (marked T x) ((draw (k + 1) ω).2 x) = ⊤) →
      ∀ K, threshold T draw K ω = some x →
        ENNReal.ofReal (cutoff N) < elapsed T draw (K + 1) ω := by
    intro ω hω K hK
    rw [elapsed_succ, passTime, hK]
    dsimp only
    rw [hω K]
    simp
  refine ⟨?_, ?_, fun ω k hk => ⟨runningTime_le hC.le hN hk, ?_⟩⟩
  · filter_upwards [hforever, hreach] with ω hω hr
    obtain ⟨K, hK⟩ := hr
    classical
    unfold interruptPass
    rw [dif_pos ⟨K, by rw [hK]; rfl, hint ω hω K hK⟩]
    rfl
  · have hgood : P ({ω | timeToMin T draw ω < ENNReal.ofReal (cutoff N)} ∩
        {ω | (∀ k, searchIterations (marked T x) ((draw (k + 1) ω).2 x) = ⊤) ∧
          ∃ k, threshold T draw k ω = some x}) =
        P {ω | timeToMin T draw ω < ENNReal.ofReal (cutoff N)} := by
      refine measure_inter_conull' (measure_mono_null (fun ω hω => ?_)
        (ae_iff.mp (hforever.and hreach)))
      exact hω.2
    refine (half_le_measure_lt_cutoff hrun hT).trans (hgood.symm.trans_le (measure_mono ?_))
    rintro ω ⟨h1, hω, K, hK⟩
    refine ⟨x, ?_, hx⟩
    have hlt : timeToMin T draw ω < ENNReal.ofReal (cutoff N) := h1
    have hKel := elapsed_eq_timeToMin hK hx
    classical
    have hex : ∃ k, (threshold T draw k ω).isSome ∧
        ENNReal.ofReal (cutoff N) < elapsed T draw (k + 1) ω :=
      ⟨K, by rw [hK]; rfl, hint ω hω K hK⟩
    have hfind : Nat.find hex = K := by
      rw [Nat.find_eq_iff]
      refine ⟨⟨by rw [hK]; rfl, hint ω hω K hK⟩, fun k hk ⟨_, hk2⟩ => ?_⟩
      have : elapsed T draw (k + 1) ω ≤ elapsed T draw K ω := elapsed_mono hk ω
      rw [hKel] at this
      exact absurd (hk2.trans_le this) (not_lt.2 hlt.le)
    unfold result interruptPass
    rw [dif_pos hex, hfind]
    dsimp only
    rw [hK]
    dsimp only
    rw [if_neg (not_lt.2 (hx (obs ω)))]
  · exact (runningTime_le hC.le hN hk).trans (cutoff_le (by omega))

/-- **The statement of item `MINFIND`.** -/
theorem statement : Statement.{u} :=
  ⟨searchFacts_proof, lemma1_proof, lemma2_proof, afterCutoff_proof, theorem1_proof⟩

end

end QCertBench.MINFIND
