import QCertBench.MINFIND.Run

/-!
# MINFIND: DH Lemma 1

* Ranks: for distinct values, `T a < T b ↔ rank a < rank b`, and `rank` is a bijection onto
  `{1, …, N}` (`rank_lt_iff`, `card_filter_rank`).
* `lemma1_step`: DH's induction on `t`. Given any history event inside `{threshold k = y}`, with
  `t = |marked T y|`, the item `x` of rank `r` is chosen in a later pass with probability
  `p(t, r) = 1/r` if `r ≤ t`, `0` otherwise. The step is DH's recursion
  `p(t, r) = (1/t)(1 + ∑_{r < rank y' ≤ t} p(rank y' − 1, r))`; the history event carries the
  induction through the passes.
* `lemma1_proof : Lemma1`.
-/

namespace QCertBench.MINFIND

open QCertBench.BBHTAVG MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

variable {N : ℕ}

/-! ## Ranks -/

section Rank

variable {α : Type*} [LinearOrder α] {T : Fin N → α}

theorem not_mem_marked_self (a : Fin N) : a ∉ marked T a := by
  simp [marked]

theorem marked_subset {a b : Fin N} (h : T a ≤ T b) : marked T a ⊆ marked T b := by
  intro j hj
  simp only [marked, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact lt_of_lt_of_le hj h

theorem rank_lt_iff (hT : Function.Injective T) {a b : Fin N} :
    T a < T b ↔ rank T a < rank T b := by
  unfold rank
  constructor
  · intro h
    have hsub : marked T a ⊂ marked T b := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨marked_subset h.le, fun he => ?_⟩
      have : a ∈ marked T b := by simp [marked, h]
      rw [← he] at this
      exact not_mem_marked_self a this
    have := Finset.card_lt_card hsub
    omega
  · intro h
    by_contra hle
    push Not at hle
    have := Finset.card_le_card (marked_subset (T := T) hle)
    omega

theorem rank_injective (hT : Function.Injective T) : Function.Injective (rank T) := by
  intro a b h
  rcases lt_trichotomy (T a) (T b) with hab | hab | hab
  · exact absurd h ((rank_lt_iff hT).1 hab).ne
  · exact hT hab
  · exact absurd h ((rank_lt_iff hT).1 hab).ne'

theorem rank_mem_Icc (a : Fin N) : rank T a ∈ Finset.Icc 1 N := by
  have h1 : (marked T a).card < N := by
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ (marked T a),
      fun he => not_mem_marked_self a (he ▸ Finset.mem_univ a)⟩)
    simpa using this
  simp only [rank, Finset.mem_Icc]
  omega

theorem image_rank (hT : Function.Injective T) :
    Finset.univ.image (rank T) = Finset.Icc 1 N := by
  refine Finset.eq_of_subset_of_card_le (fun r hr => ?_) ?_
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hr
    exact rank_mem_Icc a
  · rw [Finset.card_image_of_injective _ (rank_injective hT)]
    simp

/-- The number of items whose rank lies in `S ⊆ {1, …, N}` is `|S|`. -/
theorem card_filter_rank (hT : Function.Injective T) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) :
    (Finset.univ.filter fun y => rank T y ∈ S).card = S.card := by
  classical
  have himg : (Finset.univ.filter fun y => rank T y ∈ S).image (rank T) = S := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hr
      have : r ∈ Finset.univ.image (rank T) := by rw [image_rank hT]; exact hS hr
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 this
      exact ⟨a, hr, rfl⟩
  calc (Finset.univ.filter fun y => rank T y ∈ S).card =
        ((Finset.univ.filter fun y => rank T y ∈ S).image (rank T)).card :=
          (Finset.card_image_of_injective _ (rank_injective hT)).symm
    _ = S.card := by rw [himg]

theorem marked_eq_filter (hT : Function.Injective T) (y : Fin N) :
    marked T y = Finset.univ.filter fun y' => rank T y' < rank T y := by
  ext y'
  simp only [marked, Finset.mem_filter, Finset.mem_univ, true_and]
  exact rank_lt_iff hT

end Rank

/-! ## DH's weights -/

/-- DH's `p(t, r)`: `1/r` if `r ≤ t`, `0` otherwise. -/
def pTR (t r : ℕ) : ℝ≥0∞ :=
  if r ≤ t then (r : ℝ≥0∞)⁻¹ else 0

/-- `(1/t)(1 + (t − r)/r) = 1/r`: the sum in DH's induction step. -/
theorem weights_eq (r t : ℕ) (hr : 1 ≤ r) (hrt : r ≤ t) :
    (t : ℝ≥0∞)⁻¹ * (1 + ((t - r : ℕ) : ℝ≥0∞) * (r : ℝ≥0∞)⁻¹) = (r : ℝ≥0∞)⁻¹ := by
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have ht0 : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  rw [← ENNReal.mul_inv_cancel hr0 (ENNReal.natCast_ne_top r), ← add_mul, ← Nat.cast_add,
    Nat.add_sub_cancel' hrt, ← mul_assoc, ENNReal.inv_mul_cancel ht0 (ENNReal.natCast_ne_top t),
    one_mul]

section Weights

variable {α : Type*} [LinearOrder α] {T : Fin N → α}

/-- The weights of DH's recursion, summed over the items of rank below `R`: the item `x` itself
counts `1`, every other item `y'` counts `p(rank y' − 1, r)`, and this sums to
`1 + (R − 1 − r)/r`. -/
theorem sum_weights (hT : Function.Injective T) (x : Fin N) {R : ℕ} (hxR : rank T x < R)
    (hRN : R ≤ N + 1) :
    ∑ y' ∈ Finset.univ.filter (fun y' => rank T y' < R),
        (if y' = x then 1 else pTR (marked T y').card (rank T x)) =
      1 + ((R - 1 - rank T x : ℕ) : ℝ≥0∞) * (rank T x : ℝ≥0∞)⁻¹ := by
  classical
  have hx : x ∈ Finset.univ.filter (fun y' => rank T y' < R) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hxR⟩
  have hterm : ∀ y' ∈ Finset.univ.filter (fun y' => rank T y' < R),
      (if y' = x then 1 else pTR (marked T y').card (rank T x)) =
        (if y' = x then 1 else 0) +
          (if rank T x < rank T y' then (rank T x : ℝ≥0∞)⁻¹ else 0) := by
    intro y' _
    by_cases h : y' = x
    · subst h
      simp
    · simp only [h, if_false, zero_add, pTR]
      by_cases h' : rank T x ≤ (marked T y').card
      · have h'' : rank T x < rank T y' := by simp only [rank] at h' ⊢; omega
        simp [h', h'']
      · have h'' : ¬ rank T x < rank T y' := by simp only [rank] at h' ⊢; omega
        simp [h', h'']
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' _ x, if_pos hx,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
  congr 2
  have hset : (Finset.univ.filter fun y' => rank T y' < R ∧ rank T x < rank T y') =
      Finset.univ.filter fun y' => rank T y' ∈ Finset.Ioo (rank T x) R := by
    ext y'
    simp [and_comm]
  rw [hset, card_filter_rank hT _ (fun j hj => by
    simp only [Finset.mem_Ioo] at hj
    simp only [Finset.mem_Icc]
    omega), Nat.card_Ioo]
  exact_mod_cast (show R - rank T x - 1 = R - 1 - rank T x by omega)

end Weights

/-! ## Lemma 1 -/

section Lemma1

variable {α : Type*} [LinearOrder α] {T : Fin N → α} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {draw : ℕ → Ω → Draw N}

/-- The event "the item `x` is chosen in a pass after `k`". -/
def chosenAfter (T : Fin N → α) (draw : ℕ → Ω → Draw N) (k : ℕ) (x : Fin N) : Set Ω :=
  {ω | ∃ k' > k, threshold T draw k' ω = some x}

theorem measurableSet_chosenAfter (hrun : IsRun T P draw) (k : ℕ) (x : Fin N) :
    MeasurableSet (chosenAfter T draw k x) := by
  have : chosenAfter T draw k x = ⋃ k' ∈ Set.Ioi k, {ω | threshold T draw k' ω = some x} := by
    ext ω
    simp [chosenAfter]
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun k' _ => measurableSet_threshold' hrun k' _

/-- After pass `k` with threshold `y`, a later choice of `x` happens through the next threshold
`y'`, an item below `y`: either `y' = x`, or `x` is chosen after pass `k + 1`. -/
theorem chosenAfter_decomp (k : ℕ) (y x : Fin N) (E : Set Ω) :
    E ∩ {ω | threshold T draw k ω = some y} ∩ chosenAfter T draw k x =
      ⋃ y' ∈ marked T y, E ∩ {ω | threshold T draw k ω = some y} ∩
        {ω | threshold T draw (k + 1) ω = some y'} ∩
          (if y' = x then Set.univ else chosenAfter T draw (k + 1) x) := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, chosenAfter]
  constructor
  · rintro ⟨⟨hE, hy⟩, k', hk', hx⟩
    obtain ⟨y', hy'⟩ := threshold_isSome_of_le (T := T) (draw := draw) (k := k + 1) hk' hx
    have hlt := threshold_lt (Nat.lt_succ_self k) hy hy'
    refine ⟨y', mem_marked.2 hlt, ⟨⟨hE, hy⟩, hy'⟩, ?_⟩
    by_cases hyx : y' = x
    · rw [if_pos hyx]
      exact Set.mem_univ _
    · rw [if_neg hyx]
      refine ⟨k', lt_of_le_of_ne hk' fun he => hyx ?_, hx⟩
      rw [← he, hy'] at hx
      exact Option.some.inj hx
  · rintro ⟨y', _, ⟨⟨hE, hy⟩, hy'⟩, hc⟩
    refine ⟨⟨hE, hy⟩, ?_⟩
    by_cases hyx : y' = x
    · exact ⟨k + 1, Nat.lt_succ_self k, hyx ▸ hy'⟩
    · rw [if_neg hyx] at hc
      obtain ⟨k'', hk'', hx⟩ := hc
      exact ⟨k'', by omega, hx⟩

/-- **DH's induction on `t`** (Lemma 1), for every history event. -/
theorem lemma1_step [IsProbabilityMeasure P] (hrun : IsRun T P draw) (hT : Function.Injective T)
    (t : ℕ) :
    ∀ (k : ℕ) (y : Fin N), (marked T y).card = t → ∀ (E : Set Ω), MeasurableSet[hist draw k] E →
      ∀ x : Fin N, P (E ∩ {ω | threshold T draw k ω = some y} ∩ chosenAfter T draw k x) =
        P (E ∩ {ω | threshold T draw k ω = some y}) * pTR t (rank T x) := by
  classical
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro k y ht E hE x
  by_cases hr : rank T x ≤ t
  · -- `x` is below `y`.
    have hxy : x ∈ marked T y := by
      rw [mem_marked, rank_lt_iff hT]
      simp only [rank] at hr ⊢
      omega
    have hr1 : 1 ≤ rank T x := by simp [rank]
    set E' := E ∩ {ω | threshold T draw k ω = some y} with hE'def
    have hE' : MeasurableSet[hist draw (k + 1)] E' :=
      hist_mono (Nat.le_succ k) _ (hE.inter (measurableSet_threshold k _))
    have hstep : ∀ y' ∈ marked T y,
        P (E' ∩ {ω | threshold T draw (k + 1) ω = some y'} ∩
          (if y' = x then Set.univ else chosenAfter T draw (k + 1) x)) =
          P E' * ((t : ℝ≥0∞)⁻¹ * (if y' = x then 1 else pTR (marked T y').card (rank T x))) := by
      intro y' hy'
      have hnext := measure_next_some hrun hE hy'
      rw [ht] at hnext
      by_cases hyx : y' = x
      · rw [if_pos hyx, if_pos hyx, Set.inter_univ, hnext, mul_one]
      · rw [if_neg hyx, if_neg hyx]
        have hlt : (marked T y').card < t := by
          rw [← ht]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨marked_subset
            (mem_marked.1 hy').le, fun he => not_mem_marked_self y' (he ▸ hy')⟩)
        have h1 := ih _ hlt (k + 1) y' rfl E' hE' x
        rw [chosenAfter] at h1 ⊢
        rw [h1, hnext, mul_assoc]
    have hdisj : (↑(marked T y) : Set (Fin N)).PairwiseDisjoint fun y' =>
        E' ∩ {ω | threshold T draw (k + 1) ω = some y'} ∩
          (if y' = x then Set.univ else chosenAfter T draw (k + 1) x) := by
      intro a _ b _ hab
      refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
      have e1 : threshold T draw (k + 1) ω = some a := h1.1.2
      have e2 : threshold T draw (k + 1) ω = some b := h2.1.2
      exact Option.some.inj (e1.symm.trans e2)
    have hmeas : ∀ y' ∈ marked T y, MeasurableSet (E' ∩
        {ω | threshold T draw (k + 1) ω = some y'} ∩
          (if y' = x then Set.univ else chosenAfter T draw (k + 1) x)) := by
      intro y' _
      refine (hist_le hrun (k + 1) _ (hE'.inter (measurableSet_threshold (k + 1) _))).inter ?_
      split_ifs
      · exact MeasurableSet.univ
      · exact measurableSet_chosenAfter hrun (k + 1) x
    rw [chosenAfter_decomp, ← hE'def, measure_biUnion_finset hdisj hmeas,
      Finset.sum_congr rfl hstep, ← Finset.mul_sum, ← Finset.mul_sum, marked_eq_filter hT y,
      sum_weights hT x ((rank_lt_iff hT).1 (mem_marked.1 hxy))
        (by have := rank_mem_Icc (T := T) y; simp only [Finset.mem_Icc] at this; omega)]
    have hry : rank T y - 1 - rank T x = t - rank T x := by
      simp only [rank, ← ht]
      omega
    rw [hry, weights_eq _ _ hr1 hr, pTR, if_pos hr]
  · -- `x` is not below `y`: it is never chosen later, since thresholds decrease.
    rw [pTR, if_neg hr, mul_zero]
    refine measure_mono_null (fun ω hω => ?_) measure_empty
    obtain ⟨⟨_, hy⟩, k', hk', hx⟩ := hω
    have hlt := (rank_lt_iff hT).1 (threshold_lt hk' hy hx)
    simp only [rank] at hlt hr
    omega

theorem measure_threshold_zero (hrun : IsRun T P draw) (y : Fin N) :
    P {ω | threshold T draw 0 ω = some y} = (N : ℝ≥0∞)⁻¹ := by
  have hset : {ω | threshold T draw 0 ω = some y} = (fun ω => (draw 0 ω).1) ⁻¹' {y} := by
    ext ω
    simp [threshold]
  have hm : Measurable fun ω => (draw 0 ω).1 := measurable_fst.comp (hrun.measurable 0)
  rw [hset, ← Measure.map_apply hm (measurableSet_singleton y), hrun.init, uniformLaw]
  simp [Measure.dirac_apply', Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']

/-- **Lemma 1, searching among all `N` items**: the item of rank `r` is ever chosen with
probability `1/r`. -/
theorem lemma1_init [IsProbabilityMeasure P] (hrun : IsRun T P draw) (hT : Function.Injective T)
    (x : Fin N) :
    P {ω | ∃ k, threshold T draw k ω = some x} = ((rank T x : ℝ≥0∞))⁻¹ := by
  classical
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) x.2
  have hset : {ω | ∃ k, threshold T draw k ω = some x} =
      ⋃ y ∈ (Finset.univ : Finset (Fin N)), Set.univ ∩ {ω | threshold T draw 0 ω = some y} ∩
        (if y = x then Set.univ else chosenAfter T draw 0 x) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_univ, true_and,
      Finset.mem_univ, exists_true_left, chosenAfter]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨y, hy⟩ := threshold_isSome_of_le (T := T) (draw := draw) (k := 0) (Nat.zero_le k) hk
      refine ⟨y, hy, ?_⟩
      by_cases hyx : y = x
      · rw [if_pos hyx]
        exact Set.mem_univ _
      · rw [if_neg hyx]
        refine ⟨k, Nat.pos_of_ne_zero fun h0 => hyx ?_, hk⟩
        rw [h0, hy] at hk
        exact Option.some.inj hk
    · rintro ⟨y, hy, hc⟩
      by_cases hyx : y = x
      · exact ⟨0, hyx ▸ hy⟩
      · rw [if_neg hyx] at hc
        obtain ⟨k, _, hk⟩ := hc
        exact ⟨k, hk⟩
  have hdisj : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint fun y =>
      Set.univ ∩ {ω | threshold T draw 0 ω = some y} ∩
        (if y = x then Set.univ else chosenAfter T draw 0 x) := by
    intro a _ b _ hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
    have e1 : threshold T draw 0 ω = some a := h1.1.2
    have e2 : threshold T draw 0 ω = some b := h2.1.2
    exact Option.some.inj (e1.symm.trans e2)
  have hmeas : ∀ y ∈ (Finset.univ : Finset (Fin N)), MeasurableSet (Set.univ ∩
      {ω | threshold T draw 0 ω = some y} ∩
        (if y = x then Set.univ else chosenAfter T draw 0 x)) := by
    intro y _
    refine (MeasurableSet.univ.inter (measurableSet_threshold' hrun 0 _)).inter ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_chosenAfter hrun 0 x
  have hterm : ∀ y ∈ (Finset.univ : Finset (Fin N)),
      P (Set.univ ∩ {ω | threshold T draw 0 ω = some y} ∩
        (if y = x then Set.univ else chosenAfter T draw 0 x)) =
      (N : ℝ≥0∞)⁻¹ * (if y = x then 1 else pTR (marked T y).card (rank T x)) := by
    intro y _
    by_cases hyx : y = x
    · rw [if_pos hyx, if_pos hyx, Set.inter_univ, Set.univ_inter, measure_threshold_zero hrun,
        mul_one]
    · rw [if_neg hyx, if_neg hyx, lemma1_step hrun hT _ 0 y rfl Set.univ
        (@MeasurableSet.univ _ (hist draw 0)) x, Set.univ_inter, measure_threshold_zero hrun]
  have hfilter : (Finset.univ : Finset (Fin N)) =
      Finset.univ.filter fun y' => rank T y' < N + 1 := by
    ext y'
    have := rank_mem_Icc (T := T) y'
    simp only [Finset.mem_Icc] at this
    simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
    omega
  have hxN := rank_mem_Icc (T := T) x
  simp only [Finset.mem_Icc] at hxN
  rw [hset, measure_biUnion_finset hdisj hmeas, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    hfilter, sum_weights hT x (by omega) le_rfl,
    show N + 1 - 1 - rank T x = N - rank T x by omega,
    weights_eq _ _ (by omega) (by omega)]

/-- **DH Lemma 1.** -/
theorem lemma1_proof : Lemma1.{u} := by
  intro N α _ T hT Ω _ P _ draw hrun
  refine ⟨lemma1_init hrun hT, fun k y x => ?_⟩
  have h := lemma1_step hrun hT _ k y rfl Set.univ (@MeasurableSet.univ _ (hist draw k)) x
  rw [Set.univ_inter, chosenAfter] at h
  rw [show {ω | threshold T draw k ω = some y ∧ ∃ k' > k, threshold T draw k' ω = some x} =
    {ω | threshold T draw k ω = some y} ∩ {ω | ∃ k' > k, threshold T draw k' ω = some x} from rfl,
    h, pTR]

end Lemma1

end

end QCertBench.MINFIND
