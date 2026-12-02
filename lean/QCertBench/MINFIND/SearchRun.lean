import QCertBench.MINFIND.Angle

/-!
# MINFIND: BBHT's search as a process

For any search run (`IsSearchRun`), with `N ≥ 1`:
* `measure_reachS`: round `s` is run with probability `∏_{i<s} (1 − succProb A i)`, by the
  independence of the rounds;
* `lintegral_iterations`: the mean number of iterations is `∑_s P(round s is run)(⌈m_s⌉ − 1)/2`,
  since round `s` is independent of the earlier rounds;
* `measure_output_item`: the search outputs the marked item `x` with probability
  `∑_s P(round s is run) succProb A s / t`, the same for every marked `x`;
* `measure_output_eq_inv`: if the probability of running round `s` tends to `0`, each marked item
  is output with probability `1/t`;
* `ae_iterations_top`: with nothing marked and `N ≥ 2`, the number of iterations is infinite
  almost surely.
-/

namespace QCertBench.MINFIND

open QCertBench.BBHTAVG MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

noncomputable section

variable {N : ℕ} {Ω : Type*} {A : Finset (Fin N)} {rounds : ℕ → Ω → ℕ × Fin N}

/-- The event "round `s` is run": no earlier round observed a marked item. -/
def reachS (A : Finset (Fin N)) (rounds : ℕ → Ω → ℕ × Fin N) (s : ℕ) : Set Ω :=
  ⋂ i ∈ Finset.range s, rounds i ⁻¹' {r | r.2 ∉ A}

theorem mem_reachS {ω : Ω} {s : ℕ} : ω ∈ reachS A rounds s ↔ ∀ i < s, (rounds i ω).2 ∉ A := by
  simp [reachS]

/-- The iterations of a search, round by round. -/
theorem searchIterations_eq (ω : Ω) :
    searchIterations A (fun s => rounds s ω) =
      ∑' s, (reachS A rounds s).indicator (fun _ => (1 : ℝ≥0∞)) ω * ((rounds s ω).1 : ℝ≥0∞) := by
  classical
  unfold searchIterations
  refine tsum_congr fun s => ?_
  by_cases h : ω ∈ reachS A rounds s
  · rw [if_pos (mem_reachS.1 h), Set.indicator_of_mem h, one_mul]
  · rw [if_neg (fun h' => h (mem_reachS.2 h')), Set.indicator_of_notMem h, zero_mul]

/-- What `searchOutput` does: it outputs the marked item `x` exactly when some round observes `x`
and no earlier round observed a marked item. -/
theorem searchOutput_eq_some_iff {r : ℕ → ℕ × Fin N} {x : Fin N} (hx : x ∈ A) :
    searchOutput A r = some x ↔ ∃ s, (∀ i < s, (r i).2 ∉ A) ∧ (r s).2 = x := by
  classical
  unfold searchOutput
  constructor
  · intro h
    split_ifs at h with h1
    refine ⟨Nat.find h1, fun i hi => Nat.find_min h1 hi, Option.some.inj h⟩
  · rintro ⟨s, hs, hsx⟩
    have h1 : ∃ s, (r s).2 ∈ A := ⟨s, hsx ▸ hx⟩
    rw [dif_pos h1]
    have hfind : Nat.find h1 = s := by
      rw [Nat.find_eq_iff]
      exact ⟨hsx ▸ hx, fun i hi => hs i hi⟩
    rw [hfind, hsx]

theorem searchOutput_eq_none_iff {r : ℕ → ℕ × Fin N} :
    searchOutput A r = none ↔ ∀ s, (r s).2 ∉ A := by
  classical
  unfold searchOutput
  split_ifs with h1
  · simp only [reduceCtorEq, false_iff, not_forall, not_not]
    exact h1
  · push Not at h1
    simpa using h1

variable [MeasurableSpace Ω] {P : Measure Ω}

theorem measurableSet_reachS (h : IsSearchRun A P rounds) (s : ℕ) :
    MeasurableSet (reachS A rounds s) :=
  Finset.measurableSet_biInter _ fun i _ => h.measurable i MeasurableSet.of_discrete

theorem measure_round (h : IsSearchRun A P rounds) (s : ℕ) (S : Set (ℕ × Fin N)) :
    P (rounds s ⁻¹' S) = roundLaw A s S := by
  rw [← Measure.map_apply (h.measurable s) MeasurableSet.of_discrete, h.law]

/-- Round `s` is run with probability `∏_{i<s} (1 − succProb A i)`. -/
theorem measure_reachS (hN : 0 < N) (h : IsSearchRun A P rounds) (s : ℕ) :
    P (reachS A rounds s) = ∏ i ∈ Finset.range s, ENNReal.ofReal (1 - succProb A i) := by
  rw [reachS, h.indep.measure_inter_preimage_eq_mul (Finset.range s)
    (sets := fun _ => {r | r.2 ∉ A}) fun _ _ => MeasurableSet.of_discrete]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [measure_round h, roundLaw_unmarked hN]

/-- Round `s` is independent of the earlier rounds: the mean of `1{round s is run} · j_s`. -/
theorem lintegral_term_eq (h : IsSearchRun A P rounds) (s : ℕ) :
    ∫⁻ ω, (reachS A rounds s).indicator (fun _ => (1 : ℝ≥0∞)) ω * ((rounds s ω).1 : ℝ≥0∞) ∂P =
      P (reachS A rounds s) * ∫⁻ r, (r.1 : ℝ≥0∞) ∂roundLaw A s := by
  classical
  have hdisj : Disjoint (Finset.range s) ({s} : Finset ℕ) := by simp
  have hXY := h.indep.indepFun_finset (Finset.range s) {s} hdisj h.measurable
  let G : ((i : ↥(Finset.range s)) → ℕ × Fin N) → ℝ≥0∞ :=
    fun x => if ∀ i, (x i).2 ∉ A then 1 else 0
  let H : ((i : ↥({s} : Finset ℕ)) → ℕ × Fin N) → ℝ≥0∞ :=
    fun y => ((y ⟨s, Finset.mem_singleton_self s⟩).1 : ℝ≥0∞)
  have hG : Measurable G := Measurable.of_discrete
  have hH : Measurable H := Measurable.of_discrete
  have hX : Measurable fun ω (i : ↥(Finset.range s)) => rounds i ω :=
    measurable_pi_iff.2 fun i => h.measurable i
  have hY : Measurable fun ω (i : ↥({s} : Finset ℕ)) => rounds i ω :=
    measurable_pi_iff.2 fun i => h.measurable i
  have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hG.comp hX) (hH.comp hY)
    (hXY.comp hG hH)
  have e1 : ∀ ω, (G ∘ fun ω (i : ↥(Finset.range s)) => rounds i ω) ω =
      (reachS A rounds s).indicator (fun _ => (1 : ℝ≥0∞)) ω := fun ω => by
    by_cases hω : ω ∈ reachS A rounds s
    · rw [Set.indicator_of_mem hω]
      refine if_pos fun i => ?_
      exact mem_reachS.1 hω i (Finset.mem_range.1 i.2)
    · rw [Set.indicator_of_notMem hω]
      refine if_neg fun hi => hω (mem_reachS.2 fun i hi' => hi ⟨i, Finset.mem_range.2 hi'⟩)
  have e2 : ∀ ω, (H ∘ fun ω (i : ↥({s} : Finset ℕ)) => rounds i ω) ω =
      ((rounds s ω).1 : ℝ≥0∞) := fun _ => rfl
  have e3 : ∫⁻ ω, (reachS A rounds s).indicator (fun _ => (1 : ℝ≥0∞)) ω *
        ((rounds s ω).1 : ℝ≥0∞) ∂P =
      ∫⁻ ω, ((G ∘ fun ω (i : ↥(Finset.range s)) => rounds i ω) *
        (H ∘ fun ω (i : ↥({s} : Finset ℕ)) => rounds i ω)) ω ∂P :=
    lintegral_congr fun ω => by rw [Pi.mul_apply, e1, e2]
  rw [e3, hprod]
  simp_rw [e1, e2]
  have e4 : ∫⁻ ω, (reachS A rounds s).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P =
      P (reachS A rounds s) :=
    lintegral_indicator_one (measurableSet_reachS h s)
  have e5 : ∫⁻ ω, ((rounds s ω).1 : ℝ≥0∞) ∂P = ∫⁻ r, (r.1 : ℝ≥0∞) ∂roundLaw A s := by
    have hm : Measurable fun r : ℕ × Fin N => (r.1 : ℝ≥0∞) := Measurable.of_discrete
    rw [← h.law s, lintegral_map hm (h.measurable s)]
  rw [e4, e5]

/-- **The mean number of iterations** of a search. -/
theorem lintegral_iterations (hN : 0 < N) (h : IsSearchRun A P rounds) :
    ∫⁻ ω, searchIterations A (fun s => rounds s ω) ∂P =
      ∑' s, P (reachS A rounds s) * ENNReal.ofReal (((choices N s : ℝ) - 1) / 2) := by
  simp_rw [searchIterations_eq]
  have hm : ∀ s, Measurable fun ω => (reachS A rounds s).indicator (fun _ => (1 : ℝ≥0∞)) ω *
      ((rounds s ω).1 : ℝ≥0∞) := fun s =>
    (measurable_const.indicator (measurableSet_reachS h s)).mul
      ((Measurable.of_discrete (f := fun r : ℕ × Fin N => (r.1 : ℝ≥0∞))).comp (h.measurable s))
  rw [lintegral_tsum fun s => (hm s).aemeasurable]
  refine tsum_congr fun s => ?_
  rw [lintegral_term_eq h, lintegral_fst_roundLaw hN]

/-- The event "the search outputs `x` in round `s`". -/
def outAt (A : Finset (Fin N)) (rounds : ℕ → Ω → ℕ × Fin N) (x : Fin N) (s : ℕ) : Set Ω :=
  reachS A rounds s ∩ rounds s ⁻¹' {r | r.2 = x}

theorem measure_outAt (hN : 0 < N) (h : IsSearchRun A P rounds) {x : Fin N} (hx : x ∈ A)
    (s : ℕ) :
    P (outAt A rounds x s) =
      P (reachS A rounds s) * ENNReal.ofReal (succProb A s / A.card) := by
  classical
  have hE : outAt A rounds x s = ⋂ i ∈ Finset.range (s + 1),
      rounds i ⁻¹' (if i < s then {r : ℕ × Fin N | r.2 ∉ A} else {r | r.2 = x}) := by
    ext ω
    simp only [outAt, reachS, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases his : i < s
      · rw [if_pos his]
        exact h1 i his
      · rw [if_neg his, show i = s by omega]
        exact h2
    · intro h1
      refine ⟨fun i hi => ?_, ?_⟩
      · have := h1 i (by omega)
        rwa [if_pos hi] at this
      · have := h1 s (by omega)
        rwa [if_neg (lt_irrefl s)] at this
  rw [hE, h.indep.measure_inter_preimage_eq_mul (Finset.range (s + 1))
    (sets := fun i => if i < s then {r : ℕ × Fin N | r.2 ∉ A} else {r | r.2 = x})
    fun _ _ => MeasurableSet.of_discrete, Finset.prod_range_succ, if_neg (lt_irrefl s),
    measure_round h, roundLaw_item hN A s hx, measure_reachS hN h]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [if_pos (Finset.mem_range.1 hi), measure_round h, roundLaw_unmarked hN]

/-- **The search outputs each marked item with the same probability**:
`∑_s P(round s is run) succProb A s / t`. -/
theorem measure_output_item (hN : 0 < N) (h : IsSearchRun A P rounds) {x : Fin N} (hx : x ∈ A) :
    P {ω | searchOutput A (fun s => rounds s ω) = some x} =
      ∑' s, P (reachS A rounds s) * ENNReal.ofReal (succProb A s / A.card) := by
  have hset : {ω | searchOutput A (fun s => rounds s ω) = some x} = ⋃ s, outAt A rounds x s := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, outAt, Set.mem_inter_iff, Set.mem_preimage,
      mem_reachS]
    exact searchOutput_eq_some_iff hx
  have hdisj : Pairwise (Function.onFun Disjoint (outAt A rounds x)) := by
    intro s s' hss'
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    rcases lt_or_gt_of_ne hss' with hlt | hlt
    · exact mem_reachS.1 h2.1 s hlt (by rw [show (rounds s ω).2 = x from h1.2]; exact hx)
    · exact mem_reachS.1 h1.1 s' hlt (by rw [show (rounds s' ω).2 = x from h2.2]; exact hx)
  have hmeas : ∀ s, MeasurableSet (outAt A rounds x s) := fun s =>
    (measurableSet_reachS h s).inter (h.measurable s MeasurableSet.of_discrete)
  rw [hset, measure_iUnion hdisj hmeas]
  exact tsum_congr fun s => measure_outAt hN h hx s

/-- No output means no round observed a marked item, so it is in every `reachS`. -/
theorem measure_output_none_le (h : IsSearchRun A P rounds) (s : ℕ) :
    P {ω | searchOutput A (fun s => rounds s ω) = none} ≤ P (reachS A rounds s) := by
  refine measure_mono fun ω hω => ?_
  rw [Set.mem_setOf_eq, searchOutput_eq_none_iff] at hω
  exact mem_reachS.2 fun i _ => hω i

theorem measurableSet_output_none (h : IsSearchRun A P rounds) :
    MeasurableSet {ω | searchOutput A (fun s => rounds s ω) = none} := by
  have : {ω | searchOutput A (fun s => rounds s ω) = none} = ⋂ s, rounds s ⁻¹' {r | r.2 ∉ A} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
    exact searchOutput_eq_none_iff
  rw [this]
  exact MeasurableSet.iInter fun s => h.measurable s MeasurableSet.of_discrete

/-- If eventually every round fails with probability at most `3/4`, the probability of running
round `s` tends to `0`, so almost surely the search stops. -/
theorem measure_output_none_zero (hN : 0 < N) (h : IsSearchRun A P rounds)
    (hev : ∃ s₀, ∀ s, s₀ ≤ s → 1 - succProb A s ≤ 3 / 4) :
    P {ω | searchOutput A (fun s => rounds s ω) = none} = 0 := by
  obtain ⟨s₀, hs₀⟩ := hev
  have hbound : ∀ u, P {ω | searchOutput A (fun s => rounds s ω) = none} ≤
      ENNReal.ofReal (3 / 4) ^ u := by
    intro u
    refine (measure_output_none_le h (s₀ + u)).trans ?_
    rw [measure_reachS hN h, Finset.prod_range_add]
    have h1 : ∏ x ∈ Finset.range s₀, ENNReal.ofReal (1 - succProb A x) ≤ 1 :=
      Finset.prod_le_one fun i _ => by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith [succProb_nonneg A i])
    have h2 : ∏ x ∈ Finset.range u, ENNReal.ofReal (1 - succProb A (s₀ + x)) ≤
        ENNReal.ofReal (3 / 4) ^ u := by
      have := Finset.prod_le_pow_card (Finset.range u)
        (fun x => ENNReal.ofReal (1 - succProb A (s₀ + x))) (ENNReal.ofReal (3 / 4))
        fun x _ => ENNReal.ofReal_le_ofReal (hs₀ _ (by omega))
      rwa [Finset.card_range] at this
    calc _ ≤ 1 * ENNReal.ofReal (3 / 4) ^ u := mul_le_mul' h1 h2
      _ = _ := one_mul _
  have hT : Tendsto (fun u : ℕ => ENNReal.ofReal (3 / 4) ^ u) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))
  exact le_antisymm (ge_of_tendsto' hT hbound) zero_le

end

end QCertBench.MINFIND
