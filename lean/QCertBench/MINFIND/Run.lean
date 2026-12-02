import QCertBench.MINFIND.SearchMain

/-!
# MINFIND: the run of the algorithm as a process

* `hist draw k`: the σ-algebra of the draws `0, …, k`. The threshold of pass `k` is known from it
  (`measurableSet_threshold`), and it is independent of `draw (k + 1)` (`indep_hist`, Mathlib's
  `indep_iSup_of_disjoint`).
* `measure_step`, `lintegral_step`: so, on a history event inside `{threshold k = y}`, pass `k`'s
  search behaves as a fresh search for `marked T y`.
* `measure_next_some`, `measure_next_none`: given such an event, the next threshold is each item
  below `y` with probability `1/t`, and almost surely there is one (uniform output, `SearchFacts`).
* Pathwise facts: thresholds decrease (`threshold_lt`), and stay `none` after a `none`.
-/

namespace QCertBench.MINFIND

open QCertBench.BBHTAVG MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

variable {N : ℕ}

/-! ## Measurability of the search -/

theorem measurableSet_searchOutput (A : Finset (Fin N)) (o : Option (Fin N)) :
    MeasurableSet {r : ℕ → ℕ × Fin N | searchOutput A r = o} := by
  cases o with
  | none =>
    have : {r : ℕ → ℕ × Fin N | searchOutput A r = none} =
        ⋂ s, (fun r : ℕ → ℕ × Fin N => r s) ⁻¹' {p | p.2 ∉ A} := by
      ext r
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
      exact searchOutput_eq_none_iff
    rw [this]
    exact MeasurableSet.iInter fun s => measurable_pi_apply s MeasurableSet.of_discrete
  | some x =>
    by_cases hx : x ∈ A
    · have : {r : ℕ → ℕ × Fin N | searchOutput A r = some x} =
          ⋃ s, ((⋂ i ∈ Finset.range s, (fun r : ℕ → ℕ × Fin N => r i) ⁻¹' {p | p.2 ∉ A}) ∩
            (fun r : ℕ → ℕ × Fin N => r s) ⁻¹' {p | p.2 = x}) := by
        ext r
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_preimage, Finset.mem_range]
        exact searchOutput_eq_some_iff hx
      rw [this]
      exact MeasurableSet.iUnion fun s =>
        (Finset.measurableSet_biInter _ fun i _ =>
          measurable_pi_apply i MeasurableSet.of_discrete).inter
        (measurable_pi_apply s MeasurableSet.of_discrete)
    · have : {r : ℕ → ℕ × Fin N | searchOutput A r = some x} = ∅ := by
        ext r
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hx (Sanity.searchOutput_mem h)
      rw [this]
      exact MeasurableSet.empty

theorem measurableSet_searchOutput_map (A : Finset (Fin N)) (f : Fin N → Fin N)
    (o : Option (Fin N)) :
    MeasurableSet {r : ℕ → ℕ × Fin N | (searchOutput A r).map f = o} := by
  classical
  have : {r : ℕ → ℕ × Fin N | (searchOutput A r).map f = o} =
      ⋃ o' ∈ (Finset.univ.filter fun o' : Option (Fin N) => o'.map f = o),
        {r | searchOutput A r = o'} := by
    ext r
    simp
  rw [this]
  exact Finset.measurableSet_biUnion _ fun o' _ => measurableSet_searchOutput A o'

theorem measurable_searchIterations (A : Finset (Fin N)) : Measurable (searchIterations A) := by
  classical
  unfold searchIterations
  refine Measurable.ennreal_tsum fun s => Measurable.ite ?_ ?_ measurable_const
  · have : {r : ℕ → ℕ × Fin N | ∀ i < s, (r i).2 ∉ A} =
        ⋂ i ∈ Finset.range s, (fun r : ℕ → ℕ × Fin N => r i) ⁻¹' {p | p.2 ∉ A} := by
      ext r
      simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun i _ => measurable_pi_apply i MeasurableSet.of_discrete
  · exact (Measurable.of_discrete (f := fun p : ℕ × Fin N => (p.1 : ℝ≥0∞))).comp
      (measurable_pi_apply s)

/-! ## The history of a run -/

section Run

variable {α : Type*} [LinearOrder α] {T : Fin N → α} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {draw : ℕ → Ω → Draw N}

/-- The σ-algebra of the draws `0, …, k`. -/
def hist (draw : ℕ → Ω → Draw N) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ Set.Iic k, MeasurableSpace.comap (draw i) inferInstance

theorem comap_le_hist {i k : ℕ} (h : i ≤ k) :
    MeasurableSpace.comap (draw i) inferInstance ≤ hist draw k :=
  le_iSup₂ (f := fun j (_ : j ∈ Set.Iic k) => MeasurableSpace.comap (draw j) inferInstance) i h

theorem hist_mono {k k' : ℕ} (h : k ≤ k') : hist draw k ≤ hist draw k' :=
  iSup₂_le fun i hi => comap_le_hist (le_trans (Set.mem_Iic.1 hi) h)

theorem hist_le (hrun : IsRun T P draw) (k : ℕ) : hist draw k ≤ mΩ :=
  iSup₂_le fun i _ => (hrun.measurable i).comap_le

/-- **The draws up to `k` are independent of `draw (k + 1)`.** -/
theorem indep_hist (hrun : IsRun T P draw) (k : ℕ) :
    Indep (hist draw k) (MeasurableSpace.comap (draw (k + 1)) inferInstance) P := by
  have h := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (draw i) inferInstance)
    (fun i => (hrun.measurable i).comap_le)
    ((iIndepFun_iff_iIndep (fun _ => inferInstance) draw P).1 hrun.indep)
    (S := Set.Iic k) (T := {k + 1}) (by simp)
  simpa [hist] using h

/-- The search of pass `k` for the threshold `y` is a function of `draw (k + 1)`. -/
theorem measurable_search_comap (k : ℕ) (y : Fin N) :
    Measurable[MeasurableSpace.comap (draw (k + 1)) inferInstance]
      (fun ω => (draw (k + 1) ω).2 y) :=
  Measurable.comp (g := fun d : Draw N => d.2 y) (measurable_pi_apply y |>.comp measurable_snd)
    (comap_measurable (draw (k + 1)))

theorem threshold_succ (k : ℕ) (ω : Ω) :
    threshold T draw (k + 1) ω = (threshold T draw k ω).bind fun y =>
      (searchOutput (marked T y) ((draw (k + 1) ω).2 y)).map fun y' =>
        if T y' < T y then y' else y := rfl

/-- **The threshold of pass `k` is known from the draws up to `k`.** -/
theorem measurableSet_threshold (k : ℕ) (o : Option (Fin N)) :
    MeasurableSet[hist draw k] {ω | threshold T draw k ω = o} := by
  induction k generalizing o with
  | zero =>
    cases o with
    | none =>
      have : {ω | threshold T draw 0 ω = none} = ∅ := by
        ext ω
        simp [threshold]
      rw [this]
      exact @MeasurableSet.empty _ (hist draw 0)
    | some x =>
      have : {ω | threshold T draw 0 ω = some x} = draw 0 ⁻¹' {d | d.1 = x} := by
        ext ω
        simp [threshold]
      rw [this]
      exact comap_le_hist (draw := draw) (le_refl 0) _
        ⟨{d | d.1 = x}, measurable_fst (measurableSet_singleton x), rfl⟩
  | succ k ih =>
    have hset : {ω | threshold T draw (k + 1) ω = o} =
        ({ω | threshold T draw k ω = none} ∩ {_ω | (none : Option (Fin N)) = o}) ∪
          ⋃ y, ({ω | threshold T draw k ω = some y} ∩
            (fun ω => (draw (k + 1) ω).2 y) ⁻¹'
              {r | (searchOutput (marked T y) r).map
                (fun y' => if T y' < T y then y' else y) = o}) := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_preimage, threshold_succ]
      rcases h : threshold T draw k ω with _ | y
      · simp
      · simp
    rw [hset]
    refine MeasurableSet.union ((hist_mono (Nat.le_succ k) _ (ih none)).inter ?_)
      (MeasurableSet.iUnion fun y => (hist_mono (Nat.le_succ k) _ (ih (some y))).inter ?_)
    · by_cases h : (none : Option (Fin N)) = o
      · simp only [h, Set.setOf_true]
        exact @MeasurableSet.univ _ (hist draw (k + 1))
      · simp only [h, Set.setOf_false]
        exact @MeasurableSet.empty _ (hist draw (k + 1))
    · exact comap_le_hist (draw := draw) (le_refl (k + 1)) _
        (measurable_search_comap k y (measurableSet_searchOutput_map _ _ o))

theorem measurableSet_threshold' (hrun : IsRun T P draw) (k : ℕ) (o : Option (Fin N)) :
    MeasurableSet {ω | threshold T draw k ω = o} :=
  hist_le hrun k _ (measurableSet_threshold k o)

/-! ## One step of the run -/

/-- **One step**: a history event inside `{threshold k = y}` is independent of pass `k`'s search. -/
theorem measure_step (hrun : IsRun T P draw) {k : ℕ} {E : Set Ω}
    (hE : MeasurableSet[hist draw k] E) (y : Fin N) {B : Set (ℕ → ℕ × Fin N)}
    (hB : MeasurableSet B) :
    P (E ∩ {ω | threshold T draw k ω = some y} ∩ {ω | (draw (k + 1) ω).2 y ∈ B}) =
      P (E ∩ {ω | threshold T draw k ω = some y}) * P {ω | (draw (k + 1) ω).2 y ∈ B} :=
  (Indep_iff _ _ P).1 (indep_hist hrun k) _ _ (hE.inter (measurableSet_threshold k _))
    (measurable_search_comap k y hB)

/-- The same for means: the time of pass `k`'s search, on a history event. -/
theorem lintegral_step (hrun : IsRun T P draw) {k : ℕ} {E : Set Ω}
    (hE : MeasurableSet[hist draw k] E) (y : Fin N) :
    ∫⁻ ω, (E ∩ {ω | threshold T draw k ω = some y}).indicator (fun _ => (1 : ℝ≥0∞)) ω *
        searchIterations (marked T y) ((draw (k + 1) ω).2 y) ∂P =
      P (E ∩ {ω | threshold T draw k ω = some y}) *
        ∫⁻ ω, searchIterations (marked T y) ((draw (k + 1) ω).2 y) ∂P := by
  have hEt : MeasurableSet[hist draw k] (E ∩ {ω | threshold T draw k ω = some y}) :=
    hE.inter (measurableSet_threshold k _)
  have hf : Measurable[hist draw k]
      ((E ∩ {ω | threshold T draw k ω = some y}).indicator fun _ => (1 : ℝ≥0∞)) :=
    Measurable.indicator measurable_const hEt
  have key := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (hist_le hrun k) (hrun.measurable (k + 1)).comap_le (indep_hist hrun k)
    (f := (E ∩ {ω | threshold T draw k ω = some y}).indicator fun _ => (1 : ℝ≥0∞))
    (g := fun ω => searchIterations (marked T y) ((draw (k + 1) ω).2 y))
    hf
    ((measurable_searchIterations _).comp (measurable_search_comap k y))
  rw [key]
  congr 1
  exact lintegral_indicator_one (hist_le hrun k _ hEt)

/-- Pass `k`'s search, as a search run. -/
theorem searchRun (hrun : IsRun T P draw) (k : ℕ) (y : Fin N) :
    IsSearchRun (marked T y) P (fun s ω => (draw (k + 1) ω).2 y s) :=
  hrun.search k y

theorem mem_marked {x y : Fin N} : x ∈ marked T y ↔ T x < T y := by
  simp [marked]

/-- **The next threshold is each item below `y` with probability `1/t`**, on any history event
inside `{threshold k = y}`. -/
theorem measure_next_some [IsProbabilityMeasure P] (hrun : IsRun T P draw) {k : ℕ} {E : Set Ω}
    (hE : MeasurableSet[hist draw k] E) {x y : Fin N} (hx : x ∈ marked T y) :
    P (E ∩ {ω | threshold T draw k ω = some y} ∩ {ω | threshold T draw (k + 1) ω = some x}) =
      P (E ∩ {ω | threshold T draw k ω = some y}) * ((marked T y).card : ℝ≥0∞)⁻¹ := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) x.2
  have hset : E ∩ {ω | threshold T draw k ω = some y} ∩ {ω | threshold T draw (k + 1) ω = some x} =
      E ∩ {ω | threshold T draw k ω = some y} ∩
        {ω | (draw (k + 1) ω).2 y ∈ {r | searchOutput (marked T y) r = some x}} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, and_congr_right_iff]
    rintro ⟨_, hy⟩
    rw [threshold_succ, hy]
    show (searchOutput (marked T y) ((draw (k + 1) ω).2 y)).map _ = some x ↔ _
    constructor
    · intro h
      obtain ⟨y', hy', hxy⟩ := Option.map_eq_some_iff.1 h
      have hm := Sanity.searchOutput_mem hy'
      rw [mem_marked] at hm
      rw [if_pos hm] at hxy
      rw [hy', hxy]
    · intro h
      rw [h, Option.map_some, if_pos (mem_marked.1 hx)]
  rw [hset, measure_step hrun hE y (measurableSet_searchOutput _ _)]
  congr 1
  exact measure_output_eq hN (searchRun hrun k y) hx

/-- Almost surely the search of a pass with a smaller item stops. -/
theorem measure_next_none [IsProbabilityMeasure P] (hrun : IsRun T P draw) {k : ℕ} {y : Fin N}
    (hy : (marked T y).Nonempty) :
    P ({ω | threshold T draw k ω = some y} ∩ {ω | threshold T draw (k + 1) ω = none}) = 0 := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) y.2
  refine measure_mono_null (fun ω hω => ?_) (measure_output_none_zero hN (searchRun hrun k y)
    (fail_eventually hN hy))
  obtain ⟨h1, h2⟩ := hω
  simp only [Set.mem_setOf_eq] at h1 h2 ⊢
  rw [threshold_succ, h1] at h2
  change (searchOutput (marked T y) ((draw (k + 1) ω).2 y)).map _ = none at h2
  exact Option.map_eq_none_iff.1 h2

/-! ## Pathwise facts -/

theorem threshold_none_succ {k : ℕ} {ω : Ω} (h : threshold T draw k ω = none) :
    threshold T draw (k + 1) ω = none := by
  rw [threshold_succ, h]
  rfl

theorem threshold_none_of_le {k k' : ℕ} {ω : Ω} (h : threshold T draw k ω = none) (hk : k ≤ k') :
    threshold T draw k' ω = none := by
  induction k', hk using Nat.le_induction with
  | base => exact h
  | succ k' _ ih => exact threshold_none_succ ih

/-- After the minimum (nothing marked), there is no threshold. -/
theorem threshold_succ_of_empty {k : ℕ} {ω : Ω} {y : Fin N} (h : threshold T draw k ω = some y)
    (hy : marked T y = ∅) : threshold T draw (k + 1) ω = none := by
  rw [threshold_succ, h]
  show (searchOutput (marked T y) ((draw (k + 1) ω).2 y)).map _ = none
  rw [hy, Sanity.searchOutput_empty]
  rfl

/-- **Thresholds decrease.** -/
theorem threshold_lt {k k' : ℕ} {ω : Ω} {y z : Fin N} (hkk : k < k')
    (hy : threshold T draw k ω = some y) (hz : threshold T draw k' ω = some z) : T z < T y := by
  induction k', hkk using Nat.le_induction generalizing z with
  | base =>
    obtain ⟨y', hy', hlt⟩ := Sanity.lt_of_threshold_succ T draw k ω hz
    rw [hy] at hy'
    exact Option.some.inj hy' ▸ hlt
  | succ k' hk ih =>
    obtain ⟨y', hy', hlt⟩ := Sanity.lt_of_threshold_succ T draw k' ω hz
    exact hlt.trans (ih hy')

/-- A threshold in a later pass means there was one in every earlier pass. -/
theorem threshold_isSome_of_le {k k' : ℕ} {ω : Ω} {z : Fin N} (hk : k ≤ k')
    (hz : threshold T draw k' ω = some z) : ∃ y, threshold T draw k ω = some y := by
  rcases h : threshold T draw k ω with _ | y
  · rw [threshold_none_of_le h hk] at hz
    simp at hz
  · exact ⟨y, rfl⟩

end Run

end

end QCertBench.MINFIND
