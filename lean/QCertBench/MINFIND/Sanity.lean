import QCertBench.MINFIND.Statement
import QCertBench.BBHTAVG.Register
import QCertBench.ROT2.Sanity

/-!
# MINFIND: sanity checks for the statement

Everything here is proved; nothing here is part of the statement. Written before the statement was
frozen (AGENTS.md §3 step 2.3).

* **The laws are probability laws** for `N ≥ 1`: Grover's iteration keeps norms
  (`norm_groverIteration`), so each observation, each round and step 1's choice is a probability
  law (`isProb_observeLaw`, `roundLaw_univ`, `uniformLaw_univ`).
* **The hypotheses can hold together** (`exists_run`): for every `N ≥ 1` and every table, a run
  exists, on the infinite product of the laws of the draws. With `table_injective`, the hypotheses
  of `Lemma1`, `Lemma2`, `AfterCutoff` and `Theorem1` hold for every `N` they cover
  (`hyps_hold`).
* **`N = 1`** (`never_returns_one`, `printed_theorem1_false_one`): almost surely the algorithm is
  never interrupted, so it returns nothing; DH's Theorem 1 read literally fails at `N = 1`. This is
  why `Theorem1` assumes `N ≥ 2`.
* **`N = 2` and Lemma 1 at `r = N`** (`lemma1_max`): the item of rank `N` is chosen exactly when
  step 1 picks it, with probability `1/N = 1/r`; for `N = 2` this is Lemma 1 at `r = 2`.
  `lemma1_recursion` is DH's displayed induction step with `p = 1/r`.
* **The cut-off** at `N = 4` is `22.5 · 2 + 1.4 · 4 = 50.6` (`cutoff_four`), and `cutoff N = 2m₀`
  for every `N` (`cutoff_eq_two_m0`).
* **The search bound is `O(√(N/t))`** (`searchBound_le`): `searchBound N t ≤ 9√(N/t)` for
  `1 ≤ t ≤ N`.
* **BBHT's after-critical sum** (`bbht_printed_sum`, `bbht_reach_sum`): with success probability
  exactly `1/4` per round and cost `λ^u/2` in round `u`, BBHT's display weighs round `u` by
  `3^u/4^(u+1)` and gets `5/4` (times `λ^⌈log_λ m₀⌉`); the expected total weighs it by the
  probability `(3/4)^u` of reaching it and is `5`, four times as much (issue MIN-1).
-/

namespace QCertBench.MINFIND.Sanity

open QCertBench.BBHTAVG MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

variable {N : ℕ}

/-! ## The laws are probability laws -/

/-- Grover's iteration keeps norms: it is `−R_ψ R_K`, a product of two reflections. -/
theorem norm_groverIteration (A : Finset (Fin N)) (hN : 0 < N) (x : Register N) :
    ‖groverIteration A x‖ = ‖x‖ := by
  rw [groverIteration, ROT2.iter_apply, norm_neg,
    ← ROT2.reflSub_span_singleton (initialState N) (norm_initialState hN),
    ROT2.reflSub_eq_reflection, ROT2.reflSub_eq_reflection, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]

/-- The state after `j` Grover iterations is a unit vector. -/
theorem norm_iterate (A : Finset (Fin N)) (hN : 0 < N) (j : ℕ) :
    ‖(groverIteration A ^ j) (initialState N)‖ = 1 := by
  induction j with
  | zero => simpa using norm_initialState hN
  | succ j ih => rw [pow_succ', ContinuousLinearMap.mul_apply, norm_groverIteration A hN, ih]

theorem sum_norm_sq (φ : Register N) : ∑ i, ‖φ i‖ ^ 2 = ‖φ‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem observeLaw_univ (φ : Register N) :
    observeLaw φ Set.univ = ENNReal.ofReal (‖φ‖ ^ 2) := by
  simp only [observeLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), sum_norm_sq]

/-- Observing a unit vector is a probability law. -/
theorem isProb_observeLaw {φ : Register N} (h : ‖φ‖ = 1) : IsProbabilityMeasure (observeLaw φ) :=
  ⟨by rw [observeLaw_univ, h, one_pow, ENNReal.ofReal_one]⟩

/-- BBHT's `m` is at least `1` for `N ≥ 1`. -/
theorem one_le_bbhtM (hN : 0 < N) (s : ℕ) : 1 ≤ bbhtM N s := by
  induction s with
  | zero => simp [bbhtM]
  | succ s ih =>
    have h1 : (1 : ℝ) ≤ Real.sqrt N := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
    have hl : (1 : ℝ) ≤ lam := by norm_num [lam]
    exact le_min (one_le_mul_of_one_le_of_one_le hl ih) h1

theorem one_le_choices (hN : 0 < N) (s : ℕ) : 1 ≤ choices N s := by
  unfold choices
  refine Nat.one_le_iff_ne_zero.mpr fun h => ?_
  rw [Nat.ceil_eq_zero] at h
  linarith [one_le_bbhtM hN s]

/-- Each round's law is a probability law, for `N ≥ 1`. -/
theorem roundLaw_univ (A : Finset (Fin N)) (hN : 0 < N) (s : ℕ) :
    roundLaw A s Set.univ = 1 := by
  have hJ := one_le_choices hN s
  have h1 : ∀ j, (Measure.dirac j).prod (observeLaw ((groverIteration A ^ j) (initialState N)))
      Set.univ = 1 := fun j => by
    have := isProb_observeLaw (norm_iterate A hN j)
    exact measure_univ
  simp only [roundLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    h1, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast (by omega : choices N s ≠ 0))
    (ENNReal.natCast_ne_top _)

/-- Step 1's law is a probability law, for `N ≥ 1`. -/
theorem uniformLaw_univ (hN : 0 < N) : uniformLaw N Set.univ = 1 := by
  simp only [uniformLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top _)

instance [NeZero N] : IsProbabilityMeasure (uniformLaw N) :=
  ⟨uniformLaw_univ (Nat.pos_of_ne_zero (NeZero.ne N))⟩

instance [NeZero N] (A : Finset (Fin N)) (s : ℕ) : IsProbabilityMeasure (roundLaw A s) :=
  ⟨roundLaw_univ A (Nat.pos_of_ne_zero (NeZero.ne N)) s⟩

/-! ## A run exists -/

section Exists

variable {α : Type*} [LinearOrder α]

/-- The law of one draw: step 1's uniform index and, independently for each threshold `y`,
independent rounds of BBHT's search for `marked T y`. -/
def drawLaw [NeZero N] (T : Fin N → α) : Measure (Draw N) :=
  (uniformLaw N).prod (Measure.pi fun y => Measure.infinitePi fun s => roundLaw (marked T y) s)

instance [NeZero N] (T : Fin N → α) : IsProbabilityMeasure (drawLaw T) := by
  unfold drawLaw
  infer_instance

/-- **A run exists** for every `N ≥ 1` and every table: independent draws on the infinite product
of the laws of the draws. So `IsRun` is not vacuous. -/
theorem exists_run [NeZero N] (T : Fin N → α) :
    ∃ (P : Measure (ℕ → Draw N)) (_ : IsProbabilityMeasure P), IsRun T P (fun k ω => ω k) := by
  set P := Measure.infinitePi fun _ : ℕ => drawLaw T with hP
  refine ⟨P, inferInstance, ⟨measurable_pi_apply, ?_, ?_, ?_⟩⟩
  · exact iIndepFun_infinitePi (X := fun _ r => r) fun _ => measurable_id
  · have h1 : P.map (fun ω : ℕ → Draw N => (ω 0).1) =
        (P.map (fun ω : ℕ → Draw N => ω 0)).map Prod.fst := by
      rw [Measure.map_map measurable_fst (measurable_pi_apply 0)]
      rfl
    rw [h1, hP, Measure.infinitePi_map_eval, drawLaw, Measure.map_fst_prod, measure_univ,
      one_smul]
  · intro k y
    have hF : Measurable fun ω : ℕ → Draw N => (ω (k + 1)).2 y :=
      (measurable_pi_apply y).comp (measurable_snd.comp (measurable_pi_apply (k + 1)))
    have hmeas : ∀ s, Measurable fun ω : ℕ → Draw N => (ω (k + 1)).2 y s :=
      fun s => (measurable_pi_apply s).comp hF
    have hmap : P.map (fun ω : ℕ → Draw N => (ω (k + 1)).2 y) =
        Measure.infinitePi fun s => roundLaw (marked T y) s := by
      have e : (fun ω : ℕ → Draw N => (ω (k + 1)).2 y) =
          (Function.eval y) ∘ Prod.snd ∘ (fun ω : ℕ → Draw N => ω (k + 1)) := rfl
      rw [e, ← Measure.map_map (measurable_pi_apply y)
          (measurable_snd.comp (measurable_pi_apply (k + 1))),
        ← Measure.map_map measurable_snd (measurable_pi_apply (k + 1)), hP,
        Measure.infinitePi_map_eval, drawLaw, Measure.map_snd_prod, measure_univ, one_smul,
        Measure.pi_map_eval]
      simp only [measure_univ, Finset.prod_const_one, one_smul]
    have hlaw : ∀ s, P.map (fun ω : ℕ → Draw N => (ω (k + 1)).2 y s) = roundLaw (marked T y) s := by
      intro s
      have e : (fun ω : ℕ → Draw N => (ω (k + 1)).2 y s) =
          (fun r : ℕ → ℕ × Fin N => r s) ∘ (fun ω : ℕ → Draw N => (ω (k + 1)).2 y) := rfl
      rw [e, ← Measure.map_map (measurable_pi_apply s) hF, hmap, Measure.infinitePi_map_eval]
    refine ⟨hmeas, ?_, hlaw⟩
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmeas]
    simp_rw [hlaw]
    exact hmap

end Exists

/-- The table `T[i] = i` has distinct values. -/
theorem table_injective (N : ℕ) : Function.Injective (fun i : Fin N => (i : ℕ)) :=
  Fin.val_injective

/-- **The hypotheses hold together** for every `N ≥ 1`: a table with distinct values and a run on
it; with any `obs`, these are the hypotheses of `Lemma1`, `Lemma2`, `AfterCutoff`, and, for
`N ≥ 2`, `Theorem1`. -/
theorem hyps_hold (hN : 0 < N) :
    Function.Injective (fun i : Fin N => (i : ℕ)) ∧
      ∃ (P : Measure (ℕ → Draw N)) (_ : IsProbabilityMeasure P),
        IsRun (fun i : Fin N => (i : ℕ)) P (fun k ω => ω k) := by
  have : NeZero N := ⟨hN.ne'⟩
  exact ⟨table_injective N, exists_run _⟩

/-! ## What the definitions do -/

section Defs

variable {α : Type*} [LinearOrder α]

/-- Every output of a search is marked. -/
theorem searchOutput_mem {A : Finset (Fin N)} {r : ℕ → ℕ × Fin N} {x : Fin N}
    (h : searchOutput A r = some x) : x ∈ A := by
  classical
  unfold searchOutput at h
  split_ifs at h with h1
  exact Option.some.inj h ▸ Nat.find_spec h1

/-- A search for an empty marked set has no output. -/
theorem searchOutput_empty (r : ℕ → ℕ × Fin N) : searchOutput ∅ r = none := by
  classical
  unfold searchOutput
  rw [dif_neg]
  simp

/-- A later threshold is smaller than the one before it. -/
theorem lt_of_threshold_succ (T : Fin N → α) {Ω : Type*} (draw : ℕ → Ω → Draw N) (k : ℕ)
    (ω : Ω) {z : Fin N} (h : threshold T draw (k + 1) ω = some z) :
    ∃ y, threshold T draw k ω = some y ∧ T z < T y := by
  simp only [threshold, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨y, hy, y', hy', rfl⟩ := h
  have hm := searchOutput_mem hy'
  simp only [marked, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  exact ⟨y, hy, by rw [if_pos hm]; exact hm⟩

end Defs

/-! ## `N = 1`: the algorithm never returns -/

theorem bbhtM_one (s : ℕ) : bbhtM 1 s = 1 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [bbhtM, ih, Nat.cast_one, Real.sqrt_one, mul_one]
    norm_num [lam]

theorem choices_one (s : ℕ) : choices 1 s = 1 := by
  simp [choices, bbhtM_one]

/-- For `N = 1`, every round draws `j = 0` almost surely. -/
theorem ae_j_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Finset (Fin 1)}
    {rounds : ℕ → Ω → ℕ × Fin 1} (h : IsSearchRun A P rounds) (s : ℕ) :
    ∀ᵐ ω ∂P, (rounds s ω).1 = 0 := by
  rw [ae_iff]
  have hset : {ω | ¬ (rounds s ω).1 = 0} = rounds s ⁻¹' ({j : ℕ | j ≠ 0} ×ˢ Set.univ) := by
    ext ω
    simp
  have := isProb_observeLaw (norm_iterate A Nat.one_pos 0)
  rw [hset, ← Measure.map_apply (h.measurable s) MeasurableSet.of_discrete, h.law, roundLaw,
    choices_one]
  simp [Measure.prod_prod]

/-- **For `N = 1` the algorithm never returns**, almost surely: the only item is the minimum, the
search for a smaller item draws `j = 0` in every round, so DH's clock stays at `lg 1 = 0` and never
passes the cut-off. -/
theorem never_returns_one {α : Type*} [LinearOrder α] (T : Fin 1 → α) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {draw : ℕ → Ω → Draw 1} (hrun : IsRun T P draw)
    (obs : Ω → Fin 1) : ∀ᵐ ω ∂P, result T draw (cutoff 1) obs ω = none := by
  have hj : ∀ᵐ ω ∂P, ∀ (k : ℕ) (s : ℕ), ((draw (k + 1) ω).2 0 s).1 = 0 := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro s
    exact ae_j_zero (hrun.search k 0) s
  filter_upwards [hj] with ω hω
  have hmarked : ∀ y : Fin 1, marked T y = ∅ := fun y => by
    ext j
    simp [marked, Subsingleton.elim j y]
  have hthr : ∀ k, threshold T draw (k + 1) ω = none := by
    intro k
    induction k with
    | zero => simp [threshold, hmarked, searchOutput_empty]
    | succ k ih =>
      show (threshold T draw (k + 1) ω).bind _ = none
      rw [ih]
      rfl
  have hy0 : ∀ y : Fin 1, y = 0 := fun y => Subsingleton.elim y 0
  have hpass : ∀ k, passTime T draw k ω = 0 := by
    intro k
    cases k with
    | zero =>
      have h0 : threshold T draw 0 ω = some 0 := by
        simp only [threshold]
        rw [hy0 (draw 0 ω).1]
      simp only [passTime, h0, hmarked, Nat.cast_one, Real.logb_one, ENNReal.ofReal_zero,
        zero_add, searchIterations]
      refine ENNReal.tsum_eq_zero.mpr fun s => ?_
      rw [hω 0 s]
      simp
    | succ k => simp [passTime, hthr k]
  have hel : ∀ k, elapsed T draw k ω = 0 := fun k => by simp [elapsed, hpass]
  have hpos : 0 < cutoff 1 := by
    simp only [cutoff, Nat.cast_one, Real.sqrt_one, Real.logb_one]
    norm_num
  have hint : interruptPass T draw (cutoff 1) ω = none := by
    classical
    unfold interruptPass
    rw [dif_neg]
    push_neg
    intro k _
    rw [hel]
    exact zero_le
  simp [result, hint]

/-- **DH's Theorem 1 read literally is false for `N = 1`**: the algorithm returns the minimum with
probability `0`, not at least `1/2`. -/
theorem printed_theorem1_false_one {α : Type*} [LinearOrder α] (T : Fin 1 → α) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {draw : ℕ → Ω → Draw 1} (hrun : IsRun T P draw)
    (obs : Ω → Fin 1) :
    P {ω | ∃ x, result T draw (cutoff 1) obs ω = some x ∧ ∀ j, T x ≤ T j} = 0 := by
  refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp (never_returns_one T hrun obs))
  obtain ⟨x, hx, _⟩ := hω
  simp only [Set.mem_setOf_eq]
  rw [hx]
  simp

/-! ## Lemma 1 at `r = N`, and DH's induction step -/

/-- **Lemma 1 at `r = N`**: the item of rank `N` (the maximum) is ever chosen with probability
`1/N`, because no later threshold can be the maximum. For `N = 2` this is Lemma 1 at `r = 2`. -/
theorem lemma1_max {α : Type*} [LinearOrder α] {T : Fin N → α} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {draw : ℕ → Ω → Draw N} (hrun : IsRun T P draw) (x : Fin N)
    (hx : ∀ j, T j ≤ T x) :
    P {ω | ∃ k, threshold T draw k ω = some x} = (N : ℝ≥0∞)⁻¹ := by
  have hset : {ω | ∃ k, threshold T draw k ω = some x} = (fun ω => (draw 0 ω).1) ⁻¹' {x} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => simpa [threshold] using hk
      | succ k =>
        obtain ⟨y, _, hlt⟩ := lt_of_threshold_succ T draw k ω hk
        exact absurd (hx y) (not_le.mpr hlt)
    · intro h
      exact ⟨0, by simp [threshold, h]⟩
  have hm : Measurable fun ω => (draw 0 ω).1 := measurable_fst.comp (hrun.measurable 0)
  rw [hset, ← Measure.map_apply hm (measurableSet_singleton x), hrun.init, uniformLaw]
  simp [Measure.dirac_apply', Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']

/-- DH's induction step in Lemma 1, with `p(k − 1, r) = 1/r` for `r < k ≤ t + 1`:
`1/(t+1) + ∑_{k=r+1}^{t+1} (1/(t+1)) (1/r) = 1/r`. -/
theorem lemma1_recursion (t r : ℕ) (hr : 1 ≤ r) (hrt : r ≤ t + 1) :
    (1 : ℝ) / (t + 1) + ∑ _k ∈ Finset.Icc (r + 1) (t + 1), (1 : ℝ) / (t + 1) * (1 / r) = 1 / r := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hcast : ((t + 1 + 1 - (r + 1) : ℕ) : ℝ) = (t + 1 : ℝ) - r := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast]
  field_simp
  ring

/-! ## The cut-off and the search bound -/

/-- The cut-off is `2m₀`, with `m₀` Lemma 2's bound. -/
theorem cutoff_eq_two_m0 (N : ℕ) :
    cutoff N = 2 * (45 / 4 * Real.sqrt N + 7 / 10 * Real.logb 2 N ^ 2) := by
  unfold cutoff
  ring

theorem logb_two_four : Real.logb 2 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  norm_num

/-- **The cut-off at `N = 4`**: `22.5 √4 + 1.4 lg² 4 = 45 + 5.6 = 50.6`. -/
theorem cutoff_four : cutoff 4 = 253 / 5 := by
  have hs : Real.sqrt (4 : ℕ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hl : Real.logb 2 (4 : ℕ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num]
    exact logb_two_four
  rw [cutoff, hs, hl]
  norm_num

/-- **The search bound is `O(√(N/t))`**, as DH say: `searchBound N t ≤ 9√(N/t)` for
`1 ≤ t ≤ N`. -/
theorem searchBound_le {N t : ℕ} (ht : 1 ≤ t) (htN : t ≤ N) :
    searchBound N t ≤ 9 * Real.sqrt (N / t) := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htN' : (t : ℝ) ≤ N := by exact_mod_cast htN
  have hNt : 1 ≤ (N : ℝ) / t := (one_le_div (by linarith)).mpr htN'
  unfold searchBound
  split_ifs with h
  · have h4 : (4 : ℝ) * t ≤ 3 * N := by exact_mod_cast h
    have hN : (0 : ℝ) < N := by linarith
    -- `√(t(N − t)) ≥ √(tN)/2`, since `N − t ≥ N/4`.
    have hprod : t * (N : ℝ) / 4 ≤ t * ((N : ℝ) - t) := by nlinarith
    have hsq : Real.sqrt (t * (N : ℝ)) / 2 ≤ Real.sqrt (t * ((N : ℝ) - t)) := by
      have : Real.sqrt (t * (N : ℝ)) / 2 = Real.sqrt (t * (N : ℝ) / 4) := by
        rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [this]
      exact Real.sqrt_le_sqrt hprod
    have htn : 0 < Real.sqrt (t * (N : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hkey : 9 * (N : ℝ) / (2 * Real.sqrt (t * ((N : ℝ) - t))) ≤
        9 * (N : ℝ) / Real.sqrt (t * (N : ℝ)) := by
      apply div_le_div_of_nonneg_left (by positivity) htn
      linarith
    refine hkey.trans (le_of_eq ?_)
    -- `N/√(tN) = √(N/t)`.
    have hsqN : Real.sqrt (N : ℝ) ^ 2 = N := Real.sq_sqrt hN.le
    rw [Real.sqrt_mul (by linarith), Real.sqrt_div' _ (by linarith)]
    have hst : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN
    field_simp
    rw [hsqN]
  · have : (1 : ℝ) ≤ Real.sqrt (N / t) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hNt
    linarith

/-! ## BBHT's after-critical sum -/

/-- **BBHT's display** after the critical stage, without the factor `λ^⌈log_λ m₀⌉`:
`(1/2) ∑_u 3^u/4^(u+1) λ^u = 5/4` for `λ = 6/5`; times `λ^⌈log_λ m₀⌉ < λm₀` it gives BBHT's
`(3/2)m₀`. -/
theorem bbht_printed_sum :
    (1 / 2 : ℝ) * ∑' u : ℕ, (3 : ℝ) ^ u / 4 ^ (u + 1) * lam ^ u = 5 / 4 := by
  have e : (fun u : ℕ => (3 : ℝ) ^ u / 4 ^ (u + 1) * lam ^ u) =
      fun u : ℕ => (1 / 4 : ℝ) * (9 / 10 : ℝ) ^ u := by
    funext u
    rw [lam, show (9 / 10 : ℝ) = 3 / 4 * (6 / 5) by norm_num, mul_pow, div_pow (3 : ℝ) 4 u, pow_succ]
    ring
  rw [e, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- **The expected total** for the same rounds: round `u` is reached with probability at most
`(3/4)^u` and costs `λ^u/2` in the mean, so the sum is `(1/2) ∑_u (3/4)^u λ^u = 5`, four times
BBHT's display. -/
theorem bbht_reach_sum :
    (1 / 2 : ℝ) * ∑' u : ℕ, (3 / 4 : ℝ) ^ u * lam ^ u = 5 := by
  have e : (fun u : ℕ => (3 / 4 : ℝ) ^ u * lam ^ u) = fun u : ℕ => (9 / 10 : ℝ) ^ u := by
    funext u
    rw [lam, ← mul_pow]
    norm_num
  rw [e, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

end

end QCertBench.MINFIND.Sanity
