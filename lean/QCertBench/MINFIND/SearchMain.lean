import QCertBench.MINFIND.SearchRun

/-!
# MINFIND: the facts of BBHT's search that DH use (`SearchFacts`)

* `fail_eventually`: with `t ≥ 1` marked items, every round from some point on fails with
  probability at most `3/4` (BBHT's critical stage for `t ≤ 3N/4`; every round for `t > 3N/4`).
* `measure_output_eq`: each marked item is output with probability `1/t`.
* `lintegral_iterations_le_small`: for `1 ≤ t ≤ 3N/4`, the mean number of iterations is at most
  `9m₀`. This is BBHT's proof of Theorem 3 with the expected cost after the critical stage weighed
  by the probability of reaching each round (`3m₀ + 6m₀`); BBHT print `3m₀ + (3/2)m₀` (MIN-5).
* `lintegral_iterations_le_large`: for `t > 3N/4`, it is at most `3/2`.
* `ae_iterations_top`: with nothing marked and `N ≥ 2`, the iterations are infinite almost surely.
* `searchFacts_proof : SearchFacts`.
-/

namespace QCertBench.MINFIND

open QCertBench.BBHTAVG MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

noncomputable section

variable {N : ℕ} {Ω : Type*} {A : Finset (Fin N)} {rounds : ℕ → Ω → ℕ × Fin N}

/-- With `t ≥ 1` marked items, every round from some point on fails with probability at most
`3/4`. -/
theorem fail_eventually (hN : 0 < N) (hA : A.Nonempty) :
    ∃ s₀, ∀ s, s₀ ≤ s → 1 - succProb A s ≤ 3 / 4 := by
  have ht : 0 < A.card := Finset.card_pos.mpr hA
  rcases Nat.lt_or_ge A.card N with htN | htN
  · by_cases h4 : 4 * A.card ≤ 3 * N
    · exact ⟨_, fun s hs => by linarith [quarter_le_succProb_critical hN A ht h4 hs]⟩
    · exact ⟨0, fun s _ => by
        linarith [quarter_le_succProb_large hN A (by omega) htN s]⟩
  · have hle : A.card ≤ N := by simpa using Finset.card_le_univ A
    have hAu : A = Finset.univ :=
      Finset.eq_univ_of_card A (by simp only [Fintype.card_fin]; omega)
    subst hAu
    exact ⟨0, fun s _ => by rw [succProb_univ hN s]; norm_num⟩

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- From round `s₀` on, the probability of running a round falls by `3/4` per round. -/
theorem measure_reachS_add_le (hN : 0 < N) (h : IsSearchRun A P rounds) {s₀ : ℕ}
    (hs₀ : ∀ s, s₀ ≤ s → 1 - succProb A s ≤ 3 / 4) (u : ℕ) :
    P (reachS A rounds (s₀ + u)) ≤ P (reachS A rounds s₀) * ENNReal.ofReal (3 / 4) ^ u := by
  rw [measure_reachS hN h, measure_reachS hN h, Finset.prod_range_add]
  have := Finset.prod_le_pow_card (Finset.range u)
    (fun x => ENNReal.ofReal (1 - succProb A (s₀ + x))) (ENNReal.ofReal (3 / 4))
    fun x _ => ENNReal.ofReal_le_ofReal (hs₀ _ (by omega))
  rw [Finset.card_range] at this
  exact mul_le_mul' le_rfl this

/-- **Each marked item is output with probability `1/t`.** -/
theorem measure_output_eq (hN : 0 < N) [IsProbabilityMeasure P] (h : IsSearchRun A P rounds)
    {x : Fin N} (hx : x ∈ A) :
    P {ω | searchOutput A (fun s => rounds s ω) = some x} = ((A.card : ℝ≥0∞))⁻¹ := by
  classical
  set q := ∑' s, P (reachS A rounds s) * ENNReal.ofReal (succProb A s / A.card) with hq
  have hnone := measure_output_none_zero hN h (fail_eventually hN ⟨x, hx⟩)
  have hmeas : ∀ y ∈ A, MeasurableSet {ω | searchOutput A (fun s => rounds s ω) = some y} := by
    intro y hy
    have hset : {ω | searchOutput A (fun s => rounds s ω) = some y} = ⋃ s, outAt A rounds y s := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, outAt, Set.mem_inter_iff, Set.mem_preimage,
        mem_reachS]
      exact searchOutput_eq_some_iff hy
    rw [hset]
    exact MeasurableSet.iUnion fun s =>
      (measurableSet_reachS h s).inter (h.measurable s MeasurableSet.of_discrete)
  have hunion : {ω | searchOutput A (fun s => rounds s ω) = none}ᶜ =
      ⋃ y ∈ A, {ω | searchOutput A (fun s => rounds s ω) = some y} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hne
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
      exact ⟨y, Sanity.searchOutput_mem hy, hy⟩
    · rintro ⟨y, _, hy⟩
      rw [hy]
      exact Option.some_ne_none y
  have hdisj : (↑A : Set (Fin N)).PairwiseDisjoint
      fun y => {ω | searchOutput A (fun s => rounds s ω) = some y} := by
    intro y _ y' _ hyy'
    refine Set.disjoint_left.2 fun ω h1 h2 => hyy' ?_
    have e1 : searchOutput A (fun s => rounds s ω) = some y := h1
    have e2 : searchOutput A (fun s => rounds s ω) = some y' := h2
    exact Option.some.inj (e1.symm.trans e2)
  have hsum : P {ω | searchOutput A (fun s => rounds s ω) = none}ᶜ = A.card * q := by
    rw [hunion, measure_biUnion_finset hdisj hmeas]
    rw [Finset.sum_congr rfl fun y hy => measure_output_item hN h hy, Finset.sum_const,
      nsmul_eq_mul]
  have hone : P {ω | searchOutput A (fun s => rounds s ω) = none}ᶜ = 1 := by
    rw [measure_compl (measurableSet_output_none h) (measure_ne_top _ _), measure_univ, hnone,
      tsub_zero]
  rw [measure_output_item hN h hx, ← hq]
  rw [hone] at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum.symm)

/-! ## The mean number of iterations -/

theorem tsum_geom_ofReal (c : ℝ) (hc : 0 ≤ c) :
    ∑' u : ℕ, ENNReal.ofReal (c * (9 / 10 : ℝ) ^ u) = ENNReal.ofReal (10 * c) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun u => by positivity)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c),
    tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    show (1 - 9 / 10 : ℝ)⁻¹ = 10 by norm_num]
  congr 1
  ring

theorem lam_pow_mul (u K : ℕ) :
    (3 / 4 : ℝ) ^ u * (lam ^ (u + K) / 2) = lam ^ K / 2 * (9 / 10 : ℝ) ^ u := by
  rw [pow_add, show (9 / 10 : ℝ) = 3 / 4 * lam by norm_num [lam], mul_pow]
  ring

/-- Split a sum at `K`. -/
theorem tsum_split_le (f : ℕ → ℝ≥0∞) (K : ℕ) {a b : ℝ≥0∞}
    (h1 : ∑ s ∈ Finset.range K, f s ≤ a) (h2 : ∑' u, f (u + K) ≤ b) : ∑' s, f s ≤ a + b := by
  have hs : HasSum f (∑ s ∈ Finset.range K, f s + ∑' u, f (u + K)) :=
    (ENNReal.summable (f := fun u => f (u + K))).hasSum.sum_range_add
  rw [hs.tsum_eq]
  exact add_le_add h1 h2

/-- **The mean number of iterations for `1 ≤ t ≤ 3N/4` is at most `9m₀`.** -/
theorem lintegral_iterations_le_small (hN : 0 < N) [IsProbabilityMeasure P]
    (h : IsSearchRun A P rounds)
    (ht : 0 < A.card) (h4 : 4 * A.card ≤ 3 * N) :
    ∫⁻ ω, searchIterations A (fun s => rounds s ω) ∂P ≤
      ENNReal.ofReal (9 * (1 / Real.sin (2 * theta N A.card))) := by
  have htN : A.card < N := by omega
  have hm0one : 1 ≤ 1 / Real.sin (2 * theta N A.card) := one_le_m0 ht htN
  have hcrit : ∀ s, Nat.find (exists_critical (1 / Real.sin (2 * theta N A.card))) ≤ s →
      1 - succProb A s ≤ 3 / 4 := fun s hs => by
    linarith only [quarter_le_succProb_critical hN A ht h4 hs]
  have hpow := pow_critical_le hm0one
  generalize hK : Nat.find (exists_critical (1 / Real.sin (2 * theta N A.card))) = K at hcrit hpow
  generalize hm : 1 / Real.sin (2 * theta N A.card) = m0 at hm0one hpow ⊢
  rw [lintegral_iterations hN h]
  refine (tsum_split_le _ K (a := ENNReal.ofReal (5 / 2 * (lam ^ K - 1)))
    (b := ENNReal.ofReal (5 * lam ^ K)) ?_ ?_).trans ?_
  · -- Before the critical stage: at most `∑_{s<K} λ^s/2`.
    have h1 : ∀ s ∈ Finset.range K, P (reachS A rounds s) *
        ENNReal.ofReal (((choices N s : ℝ) - 1) / 2) ≤ ENNReal.ofReal (lam ^ s / 2) :=
      fun s _ => by
        calc _ ≤ 1 * ENNReal.ofReal (((choices N s : ℝ) - 1) / 2) :=
              mul_le_mul' prob_le_one le_rfl
          _ ≤ ENNReal.ofReal (lam ^ s / 2) := by
              rw [one_mul]
              exact ENNReal.ofReal_le_ofReal (half_choices_le hN s)
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => div_nonneg (pow_nonneg lam_pos.le s) (by norm_num),
      ← Finset.sum_div,
      geom_sum_eq lam_gt_one.ne']
    congr 1
    rw [lam]
    ring
  · -- After it: at most `∑_u (3/4)^u λ^(K+u)/2 = 5λ^K`.
    have h1 : ∀ u, P (reachS A rounds (u + K)) *
        ENNReal.ofReal (((choices N (u + K) : ℝ) - 1) / 2) ≤
          ENNReal.ofReal (lam ^ K / 2 * (9 / 10 : ℝ) ^ u) := fun u => by
      have hr := measure_reachS_add_le hN h hcrit u
      rw [add_comm K u] at hr
      calc _ ≤ (1 * ENNReal.ofReal (3 / 4) ^ u) * ENNReal.ofReal (lam ^ (u + K) / 2) :=
            mul_le_mul' (hr.trans (mul_le_mul' prob_le_one le_rfl))
              (ENNReal.ofReal_le_ofReal (half_choices_le hN _))
        _ = ENNReal.ofReal (lam ^ K / 2 * (9 / 10 : ℝ) ^ u) := by
            rw [one_mul, ← ENNReal.ofReal_pow (by norm_num),
              ← ENNReal.ofReal_mul (pow_nonneg (by norm_num) u), lam_pow_mul]
    refine (ENNReal.tsum_le_tsum h1).trans (le_of_eq ?_)
    rw [tsum_geom_ofReal _ (div_nonneg (pow_nonneg lam_pos.le K) (by norm_num))]
    congr 1
    ring
  · have hK1 : 1 ≤ lam ^ K := one_le_pow₀ lam_gt_one.le
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [lam] at hpow hK1 ⊢
    linarith

/-- **The mean number of iterations for `t > 3N/4` is at most `3/2`.** -/
theorem lintegral_iterations_le_large (hN : 0 < N) [IsProbabilityMeasure P]
    (h : IsSearchRun A P rounds)
    (h4 : 3 * N < 4 * A.card) :
    ∫⁻ ω, searchIterations A (fun s => rounds s ω) ∂P ≤ ENNReal.ofReal (3 / 2) := by
  have hle : A.card ≤ N := by simpa using Finset.card_le_univ A
  have hfail : ∀ s, 1 ≤ s → 1 - succProb A s ≤ 3 / 4 := by
    intro s _
    rcases Nat.lt_or_ge A.card N with htN | htN
    · linarith [quarter_le_succProb_large hN A h4 htN s]
    · have hAu : A = Finset.univ :=
        Finset.eq_univ_of_card A (by simp only [Fintype.card_fin]; omega)
      subst hAu
      rw [succProb_univ hN s]
      norm_num
  have hreach1 : P (reachS A rounds 1) ≤ ENNReal.ofReal (1 / 4) := by
    rw [measure_reachS hN h, Finset.prod_range_one, succProb_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h4' : (3 : ℝ) * N < 4 * A.card := by exact_mod_cast h4
    have : (3 : ℝ) / 4 ≤ (A.card : ℝ) / N := by
      rw [div_le_div_iff₀ (by norm_num) hN']
      linarith
    linarith
  rw [lintegral_iterations hN h]
  refine (tsum_split_le _ 1 (a := 0) (b := ENNReal.ofReal (3 / 2)) ?_ ?_).trans (by simp)
  · rw [Finset.sum_range_one, choices_zero]
    simp
  · have h1 : ∀ u, P (reachS A rounds (u + 1)) *
        ENNReal.ofReal (((choices N (u + 1) : ℝ) - 1) / 2) ≤
          ENNReal.ofReal (lam / 8 * (9 / 10 : ℝ) ^ u) := fun u => by
      have hr := measure_reachS_add_le hN h hfail u
      rw [add_comm 1 u] at hr
      calc _ ≤ (ENNReal.ofReal (1 / 4) * ENNReal.ofReal (3 / 4) ^ u) *
            ENNReal.ofReal (lam ^ (u + 1) / 2) :=
            mul_le_mul' (hr.trans (mul_le_mul' hreach1 le_rfl))
              (ENNReal.ofReal_le_ofReal (half_choices_le hN _))
        _ = ENNReal.ofReal (lam / 8 * (9 / 10 : ℝ) ^ u) := by
            rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [pow_succ, show (9 / 10 : ℝ) = 3 / 4 * lam by norm_num [lam], mul_pow]
            ring
    refine (ENNReal.tsum_le_tsum h1).trans (le_of_eq ?_)
    rw [tsum_geom_ofReal _ (by norm_num [lam])]
    congr 1
    norm_num [lam]

/-! ## Nothing marked: the search runs forever -/

theorem roundLaw_j_zero (hN : 0 < N) (A : Finset (Fin N)) (s : ℕ) :
    roundLaw A s {r | r.1 = 0} = ((choices N s : ℝ≥0∞))⁻¹ := by
  have hset : {r : ℕ × Fin N | r.1 = 0} = ({0} : Set ℕ) ×ˢ Set.univ := by
    ext r
    simp
  have hJ := Sanity.one_le_choices hN s
  rw [hset]
  simp only [roundLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single 0]
  · have := Sanity.isProb_observeLaw (Sanity.norm_iterate A hN 0)
    rw [Measure.prod_prod, measure_univ, mul_one, Measure.dirac_apply_of_mem (Set.mem_singleton 0), mul_one]
  · intro j _ hj
    have := Sanity.isProb_observeLaw (Sanity.norm_iterate A hN j)
    rw [Measure.prod_prod, measure_univ, mul_one,
      Measure.dirac_apply' _ (measurableSet_singleton 0), Set.indicator_of_notMem
      (by simpa using hj), mul_zero]
  · intro h0
    exact absurd (Finset.mem_range.2 (by omega)) h0

/-- **With nothing marked and `N ≥ 2`, the search runs forever**: almost surely its iterations
are infinite, since every round after the first draws `j ≥ 1` with probability at least `1/2`,
independently. -/
theorem ae_iterations_top (hN : 2 ≤ N) [IsProbabilityMeasure P]
    (h : IsSearchRun (∅ : Finset (Fin N)) P rounds) :
    ∀ᵐ ω ∂P, searchIterations ∅ (fun s => rounds s ω) = ⊤ := by
  classical
  have hN0 : 0 < N := by omega
  -- For each `s₀`, almost surely some round after `s₀` has `j ≠ 0`.
  have hev : ∀ s₀ : ℕ, ∀ᵐ ω ∂P, ∃ s, s₀ < s ∧ (rounds s ω).1 ≠ 0 := by
    intro s₀
    rw [ae_iff]
    push Not
    have hbound : ∀ u, P {ω | ∀ s, s₀ < s → (rounds s ω).1 = 0} ≤
        ENNReal.ofReal (1 / 2) ^ u := by
      intro u
      have hsub : {ω | ∀ s, s₀ < s → (rounds s ω).1 = 0} ⊆
          ⋂ i ∈ Finset.Ico (s₀ + 1) (s₀ + 1 + u), rounds i ⁻¹' {r | r.1 = 0} := by
        intro ω hω
        simp only [Set.mem_iInter, Finset.mem_Ico, Set.mem_preimage, Set.mem_setOf_eq]
        exact fun i hi => hω i (by omega)
      refine (measure_mono hsub).trans ?_
      rw [h.indep.measure_inter_preimage_eq_mul (Finset.Ico (s₀ + 1) (s₀ + 1 + u))
        (sets := fun _ => {r | r.1 = 0}) fun _ _ => MeasurableSet.of_discrete]
      have := Finset.prod_le_pow_card (Finset.Ico (s₀ + 1) (s₀ + 1 + u))
        (fun i => P (rounds i ⁻¹' {r | r.1 = 0})) (ENNReal.ofReal (1 / 2)) fun i hi => by
          rw [measure_round h, roundLaw_j_zero hN0]
          have h2 := two_le_choices hN (s := i) (by simp at hi; omega)
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
          exact ENNReal.inv_le_inv.2 (by exact_mod_cast h2)
      simpa using this
    have hT : Tendsto (fun u : ℕ => ENNReal.ofReal (1 / 2) ^ u) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))
    exact le_antisymm (ge_of_tendsto' hT hbound) zero_le
  rw [← ae_all_iff] at hev
  filter_upwards [hev] with ω hω
  -- Infinitely many rounds with `j ≥ 1` make the sum infinite.
  by_contra hne
  have hall : ∀ s, (∀ i < s, (rounds i ω).2 ∉ (∅ : Finset (Fin N))) := fun s i _ => by simp
  have hsum : searchIterations ∅ (fun s => rounds s ω) = ∑' s, ((rounds s ω).1 : ℝ≥0∞) := by
    unfold searchIterations
    exact tsum_congr fun s => if_pos (hall s)
  rw [hsum] at hne
  have hlim := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hne
  have hev2 : ∀ᶠ s in atTop, ((rounds s ω).1 : ℝ≥0∞) < 1 :=
    (tendsto_order.1 hlim).2 1 zero_lt_one
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 hev2
  obtain ⟨s, hs, hj⟩ := hω s₀
  have := hs₀ s hs.le
  exact hj (Nat.cast_lt_one.mp this)

/-! ## `SearchFacts` -/

/-- **The subroutine, as DH use it.** -/
theorem searchFacts_proof : SearchFacts.{u} := by
  intro N A Ω _ P _ rounds h
  refine ⟨fun ω x hx => Sanity.searchOutput_mem hx, fun hA => ?_, fun hA => ?_⟩
  · have hN : 0 < N := by
      obtain ⟨x, _⟩ := hA
      exact lt_of_le_of_lt (Nat.zero_le _) x.2
    refine ⟨fun x hx => measure_output_eq hN h hx, ?_⟩
    have ht : 0 < A.card := Finset.card_pos.mpr hA
    unfold searchBound
    split_ifs with h4
    · refine (lintegral_iterations_le_small hN h ht h4).trans (le_of_eq ?_)
      rw [one_div_sin_two_theta ht (by omega)]
      congr 1
      ring
    · exact lintegral_iterations_le_large hN h (by omega)
  · subst hA
    refine ⟨fun ω => Sanity.searchOutput_empty _, fun hN => ae_iterations_top hN h⟩

end

end QCertBench.MINFIND
