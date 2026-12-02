import QCertBench.MINFIND.Sanity
import QCertBench.BBHTAVG.Main

/-!
# MINFIND: one round of BBHT's search

* `constOn_stateAfter`: Grover's iteration keeps the marked coordinates equal, so observing after
  `j` iterations gives each marked item with probability `solutionProb / t` (`item_prob`). This is
  DH's "return one of them with equal probability" (reading R14), a local derivation.
* `roundLaw_snd`: the probability that round `s` observes an item of a set `S`, as an average over
  `j` (BBHT Lemma 2's first line).
* `succProb`: the probability that round `s` observes a marked item; `roundLaw_marked`,
  `roundLaw_item`, `roundLaw_unmarked`.
* `lintegral_fst_roundLaw`: the mean of `j` is `(⌈m⌉ − 1)/2`.
-/

namespace QCertBench.MINFIND

open QCertBench.BBHTAVG MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

variable {N : ℕ}

/-- The state after `j` Grover iterations from `|Ψ₀⟩`. -/
def stateAfter (A : Finset (Fin N)) (j : ℕ) : Register N :=
  (groverIteration A ^ j) (initialState N)

theorem stateAfter_def (A : Finset (Fin N)) (j : ℕ) :
    (groverIteration A ^ j) (initialState N) = stateAfter A j := rfl

/-- The probability that round `s` observes a marked item: BBHT's average over `j` uniform in
`{0, …, ⌈m⌉ − 1}` of the probability after `j` iterations. -/
def succProb (A : Finset (Fin N)) (s : ℕ) : ℝ :=
  average (choices N s) fun j => solutionProb A (stateAfter A j)

/-! ## Equal marked amplitudes -/

/-- All marked coordinates are equal. -/
def ConstOn (A : Finset (Fin N)) (v : Register N) : Prop :=
  ∀ i ∈ A, ∀ i' ∈ A, v i = v i'

theorem constOn_initial (A : Finset (Fin N)) : ConstOn A (initialState N) :=
  fun i _ i' _ => by rw [initialState_apply, initialState_apply]

theorem constOn_grover {A : Finset (Fin N)} {v : Register N} (h : ConstOn A v) :
    ConstOn A (groverIteration A v) := by
  intro i hi i' hi'
  rw [groverIteration, ROT2.iter_apply', ROT2.reflSub_apply, starProjection_solutionSpace]
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, keep_apply,
    if_pos hi, if_pos hi', initialState_apply, smul_eq_mul]
  rw [h i hi i' hi']

theorem stateAfter_succ (A : Finset (Fin N)) (j : ℕ) :
    stateAfter A (j + 1) = groverIteration A (stateAfter A j) := by
  rw [stateAfter, stateAfter, pow_succ', ContinuousLinearMap.mul_apply]

theorem constOn_stateAfter (A : Finset (Fin N)) (j : ℕ) : ConstOn A (stateAfter A j) := by
  induction j with
  | zero => simpa [stateAfter] using constOn_initial A
  | succ j ih => rw [stateAfter_succ]; exact constOn_grover ih

/-- **Equal probability on the marked items**: after `j` iterations, each marked item is observed
with probability `solutionProb / t`. -/
theorem item_prob (A : Finset (Fin N)) (j : ℕ) {x : Fin N} (hx : x ∈ A) :
    ‖stateAfter A j x‖ ^ 2 = solutionProb A (stateAfter A j) / A.card := by
  have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  rw [solutionProb, Finset.sum_congr rfl fun i hi => by rw [constOn_stateAfter A j i hi x hx],
    Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem norm_stateAfter (A : Finset (Fin N)) (hN : 0 < N) (j : ℕ) : ‖stateAfter A j‖ = 1 :=
  Sanity.norm_iterate A hN j

/-- The marked and unmarked probabilities add up to one. -/
theorem solutionProb_add_compl (A : Finset (Fin N)) (hN : 0 < N) (j : ℕ) :
    solutionProb A (stateAfter A j) + ∑ i ∈ Finset.univ \ A, ‖stateAfter A j i‖ ^ 2 = 1 := by
  rw [solutionProb, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset
    (Finset.subset_univ A), Sanity.sum_norm_sq, norm_stateAfter A hN j, one_pow]

theorem solutionProb_nonneg (A : Finset (Fin N)) (φ : Register N) : 0 ≤ solutionProb A φ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem solutionProb_le_one (A : Finset (Fin N)) (hN : 0 < N) (j : ℕ) :
    solutionProb A (stateAfter A j) ≤ 1 := by
  have := solutionProb_add_compl A hN j
  have h2 : (0 : ℝ) ≤ ∑ i ∈ Finset.univ \ A, ‖stateAfter A j i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-! ## The law of a round on sets -/

theorem observeLaw_finset (φ : Register N) (S : Finset (Fin N)) :
    observeLaw φ (S : Set (Fin N)) = ENNReal.ofReal (∑ i ∈ S, ‖φ i‖ ^ 2) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [observeLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := (S : Set (Fin N))))]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Set.indicator_of_mem (Finset.mem_coe.mpr hi), Pi.one_apply, mul_one]
  · intro i _ hi
    rw [Set.indicator_of_notMem (by simpa using hi), mul_zero]

theorem average_nonneg {m : ℕ} {p : ℕ → ℝ} (h : ∀ j, 0 ≤ p j) : 0 ≤ average m p :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (h j)

/-- **The law of a round on a set of items**: round `s` observes an item of `S` with probability
the average over `j` of `∑_{i ∈ S} ‖φ_j i‖²`. -/
theorem roundLaw_snd (hN : 0 < N) (A : Finset (Fin N)) (s : ℕ) (S : Finset (Fin N)) :
    roundLaw A s {r | r.2 ∈ S} =
      ENNReal.ofReal (average (choices N s) fun j => ∑ i ∈ S, ‖stateAfter A j i‖ ^ 2) := by
  have hset : {r : ℕ × Fin N | r.2 ∈ S} = Set.univ ×ˢ (S : Set (Fin N)) := by
    ext r
    simp
  have hJ : (0 : ℝ) < choices N s := by exact_mod_cast Sanity.one_le_choices hN s
  rw [hset, BBHTAVG.average, ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
  simp only [roundLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := Sanity.isProb_observeLaw (Sanity.norm_iterate A hN j)
  rw [Measure.prod_prod, measure_univ, one_mul, stateAfter_def, observeLaw_finset,
    ENNReal.ofReal_mul (by positivity), one_div, ENNReal.ofReal_inv_of_pos hJ,
    ENNReal.ofReal_natCast]

theorem average_const (m : ℕ) (hm : 0 < m) (c : ℝ) : average m (fun _ => c) = c := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [BBHTAVG.average, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

theorem average_sub (m : ℕ) (p q : ℕ → ℝ) :
    average m (fun j => p j - q j) = average m p - average m q := by
  simp only [BBHTAVG.average, mul_sub, Finset.sum_sub_distrib]

theorem average_div (m : ℕ) (p : ℕ → ℝ) (c : ℝ) :
    average m (fun j => p j / c) = average m p / c := by
  simp only [BBHTAVG.average, Finset.sum_div]
  refine Finset.sum_congr rfl fun _ _ => by ring

/-- Round `s` observes a marked item with probability `succProb A s`. -/
theorem roundLaw_marked (hN : 0 < N) (A : Finset (Fin N)) (s : ℕ) :
    roundLaw A s {r | r.2 ∈ A} = ENNReal.ofReal (succProb A s) := by
  rw [roundLaw_snd hN, succProb]
  rfl

/-- Round `s` observes the marked item `x` with probability `succProb A s / t`. -/
theorem roundLaw_item (hN : 0 < N) (A : Finset (Fin N)) (s : ℕ) {x : Fin N} (hx : x ∈ A) :
    roundLaw A s {r | r.2 = x} = ENNReal.ofReal (succProb A s / A.card) := by
  have hset : {r : ℕ × Fin N | r.2 = x} = {r | r.2 ∈ ({x} : Finset (Fin N))} := by
    ext r
    simp
  rw [hset, roundLaw_snd hN, succProb, ← average_div]
  congr 2
  funext j
  rw [Finset.sum_singleton, item_prob A j hx]

/-- Round `s` observes an unmarked item with probability `1 − succProb A s`. -/
theorem roundLaw_unmarked (hN : 0 < N) (A : Finset (Fin N)) (s : ℕ) :
    roundLaw A s {r | r.2 ∉ A} = ENNReal.ofReal (1 - succProb A s) := by
  have hset : {r : ℕ × Fin N | r.2 ∉ A} = {r | r.2 ∈ Finset.univ \ A} := by
    ext r
    simp
  rw [hset, roundLaw_snd hN, succProb,
    ← average_const (choices N s) (Sanity.one_le_choices hN s) 1, ← average_sub]
  congr 2
  funext j
  linarith [solutionProb_add_compl A hN j]

theorem succProb_nonneg (A : Finset (Fin N)) (s : ℕ) : 0 ≤ succProb A s :=
  average_nonneg fun j => solutionProb_nonneg A _

theorem succProb_le_one (hN : 0 < N) (A : Finset (Fin N)) (s : ℕ) : succProb A s ≤ 1 := by
  have h1 : succProb A s ≤ average (choices N s) fun _ => (1 : ℝ) := by
    unfold succProb BBHTAVG.average
    refine Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (solutionProb_le_one A hN j) (by positivity)
  rwa [average_const _ (Sanity.one_le_choices hN s)] at h1

/-! ## The mean of `j` -/

theorem sum_range_cast (J : ℕ) : ∑ j ∈ Finset.range J, (j : ℝ) = J * ((J : ℝ) - 1) / 2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **The mean number of iterations of round `s`** is `(⌈m⌉ − 1)/2`. -/
theorem lintegral_fst_roundLaw (hN : 0 < N) (A : Finset (Fin N)) (s : ℕ) :
    ∫⁻ r, (r.1 : ℝ≥0∞) ∂roundLaw A s = ENNReal.ofReal (((choices N s : ℝ) - 1) / 2) := by
  have hJ : (0 : ℝ) < choices N s := by exact_mod_cast Sanity.one_le_choices hN s
  have hterm : ∀ j : ℕ, ∫⁻ r, (r.1 : ℝ≥0∞) ∂(Measure.dirac j).prod
      (observeLaw ((groverIteration A ^ j) (initialState N))) = (j : ℝ≥0∞) := fun j => by
    have := Sanity.isProb_observeLaw (Sanity.norm_iterate A hN j)
    rw [Measure.dirac_prod, lintegral_map (by fun_prop) (by fun_prop)]
    simp only [lintegral_const, measure_univ, mul_one]
  simp only [roundLaw, lintegral_finsetSum_measure, lintegral_smul_measure, hterm, smul_eq_mul]
  have e : ∀ j ∈ Finset.range (choices N s), ((choices N s : ℝ≥0∞))⁻¹ * (j : ℝ≥0∞) =
      ENNReal.ofReal ((1 / (choices N s : ℝ)) * j) := fun j _ => by
    rw [ENNReal.ofReal_mul (by positivity), one_div, ENNReal.ofReal_inv_of_pos hJ,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [Finset.sum_congr rfl e, ← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity,
    ← Finset.mul_sum, sum_range_cast]
  congr 1
  field_simp

end

end QCertBench.MINFIND
