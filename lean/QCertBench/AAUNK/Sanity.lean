import QCertBench.AAUNK.Lower
import QCertBench.AA.Sanity

/-!
# AAUNK: sanity checks (not part of the proof)

* The laws of a round are probability measures for a unitary `𝒜` (`Basic.lean`). In a run, step 3
  is good with probability `a` (`prob_stepThree_good`), step 7 is bad with `1 − stepSevenProb`
  (`prob_stepSeven_bad`), and step 5 picks each `k ∈ {1, …, M}` with probability `1/M`
  (`prob_pick`).
* `stop_at_step_three`, `stop_at_step_seven`: the cost and output of a run that stops in its first
  round.
* `exists_run`: a run exists for all `1 < c`, `U` and `χ`, so `IsRun` is not vacuous.
* `hyps_hold_pos`, `hyps_hold_zero`: the hypotheses of both parts of `Theorem3` hold for some
  unitary and some run, for every `a ∈ (0, 1]` and for `a = 0`; `eq9_hyps_hold` does the same for
  `Eq9Corrected`, for every `a ∈ (0, 3/4)`.
* `qsearchConst_pos`, `qsearchLowerConst_pos`: the bounds are positive numbers on the whole range
  of `c`.
* `rangeSize_three_halves`, `eq9_false_at_four`, `printed_eq9_false`: BHMT's printed Eq. (9) fails
  on QSearch's schedule, for `c = 3/2`, `l = 3` (our round `2`), `M = 4`, `a = 7/10`.
* `schedule_angles`: the trigonometry of AA-4, a local derivation that no source states.
-/

namespace QCertBench.AAUNK.Sanity

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AA Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

variable {n : ℕ}

/-! ## A run exists -/

/-- **A run exists** for all `1 < c`, unitary `U` and `χ`: independent rounds on the infinite
product of the laws of the rounds. So `IsRun` is not vacuous. -/
theorem exists_run {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    {c : ℝ} (hc : 1 < c) :
    ∃ (P : Measure (ℕ → Round n)) (_ : IsProbabilityMeasure P),
      IsRun c U χ P (fun l ω => ω l) := by
  have : ∀ l, IsProbabilityMeasure (roundLaw U χ c l) := roundLaw_isProb hU χ hc
  refine ⟨Measure.infinitePi (roundLaw U χ c), inferInstance, measurable_pi_apply, ?_, ?_⟩
  · exact iIndepFun_infinitePi (X := fun _ r => r) fun _ => measurable_id
  · exact fun l => Measure.infinitePi_map_eval _ l

/-- The hypotheses of the case `a > 0` of `Theorem3` hold, for every `a ∈ (0, 1]` and `1 < c`. -/
theorem hyps_hold_pos (a c : ℝ) (h0 : 0 < a) (h1 : a ≤ 1) (hc : 1 < c) :
    ∃ θ : ℝ, AA.Sanity.exU θ ∈ unitaryGroup (Qubits 1) ℂ ∧
      goodProb AA.Sanity.exχ (act (AA.Sanity.exU θ) (ket 0)) = a ∧
      ∃ (P : Measure (ℕ → Round 1)) (_ : IsProbabilityMeasure P),
        IsRun c (AA.Sanity.exU θ) AA.Sanity.exχ P (fun l ω => ω l) := by
  obtain ⟨θ, _, _, _, _, hU, hp⟩ := AA.Sanity.theorem2_hyps a h0 h1
  exact ⟨θ, hU, hp, exists_run hU _ hc⟩

/-- The hypotheses of the case `a = 0` of `Theorem3` hold: `χ` is false everywhere. -/
theorem hyps_hold_zero (c : ℝ) (hc : 1 < c) (U : Op n) (hU : U ∈ unitaryGroup (Qubits n) ℂ) :
    goodProb (fun _ : Qubits n => 0) (act U (ket 0)) = 0 ∧
      ∃ (P : Measure (ℕ → Round n)) (_ : IsProbabilityMeasure P),
        IsRun c U (fun _ => 0) P (fun l ω => ω l) := by
  refine ⟨?_, exists_run hU _ hc⟩
  rw [goodProb_eq_sum]
  simp

/-- The hypotheses of `Eq9Corrected` hold, for every `a ∈ (0, 3/4)`. -/
theorem eq9_hyps_hold (a : ℝ) (h0 : 0 < a) (h1 : a < 3 / 4) :
    ∃ θ : ℝ, AA.Sanity.exU θ ∈ unitaryGroup (Qubits 1) ℂ ∧
      goodProb AA.Sanity.exχ (act (AA.Sanity.exU θ) (ket 0)) = a := by
  obtain ⟨θ, _, _, _, _, hU, hp⟩ := AA.Sanity.theorem2_hyps a h0 (by linarith)
  exact ⟨θ, hU, hp⟩

/-- The bound is a positive number on the whole range of `c`. -/
theorem qsearchConst_pos {c : ℝ} (h1 : 1 < c) (h2 : c < 2) : 0 < qsearchConst c := by
  have hc0 : 0 < 1 - c / 2 := by linarith
  have hc1 : 0 < c - 1 := by linarith
  unfold qsearchConst
  positivity

/-- The lower constant is a positive number on the whole range of `c`. -/
theorem qsearchLowerConst_pos {c : ℝ} (h1 : 1 < c) : 0 < qsearchLowerConst c := by
  have hc0 : 0 < c := by linarith
  have hcc : 1 < c ^ 2 := one_lt_pow₀ h1 two_ne_zero
  have hfrac : 0 < (c ^ 2 - 1) / (56 * c ^ 2) := div_pos (by linarith) (by positivity)
  unfold qsearchLowerConst
  have := Real.sqrt_pos.mpr hfrac
  positivity

/-! ## The definitions mean what they say -/

/-- In a run, step 3 finds a good outcome with probability `a`. -/
theorem prob_stepThree_good {c : ℝ} {U : Op n} {χ : Qubits n → Fin 2} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {rounds : ℕ → Ω → Round n} (hrun : IsRun c U χ P rounds)
    (hU : U ∈ unitaryGroup (Qubits n) ℂ) (hc : 1 < c) (l : ℕ) :
    P {ω | χ (rounds l ω).1 = 1} = ENNReal.ofReal (goodProb χ (act U (ket 0))) := by
  have := pickLaw_isProb hU χ (rangeSize_pos hc l)
  have hset : {ω | χ (rounds l ω).1 = 1} = rounds l ⁻¹' ({x | χ x = 1} ×ˢ Set.univ) := by
    ext ω
    simp
  rw [hset, ← Measure.map_apply (hrun.measurable l) MeasurableSet.of_discrete, hrun.law, roundLaw,
    Measure.prod_prod, measure_univ, mul_one, bornLaw_good, attemptState_zero hU]

/-- In a run, step 7 finds a bad outcome with probability `1 − stepSevenProb` at the round's
range. -/
theorem prob_stepSeven_bad {c : ℝ} {U : Op n} {χ : Qubits n → Fin 2} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {rounds : ℕ → Ω → Round n} (hrun : IsRun c U χ P rounds)
    (hU : U ∈ unitaryGroup (Qubits n) ℂ) (hc : 1 < c) (l : ℕ) :
    P {ω | χ (rounds l ω).2.2 ≠ 1} = ENNReal.ofReal (1 - stepSevenProb U χ (rangeSize c l)) := by
  have := bornLaw_isProb (norm_attemptState hU χ 0)
  have := pickLaw_isProb hU χ (rangeSize_pos hc l)
  have hset : {ω | χ (rounds l ω).2.2 ≠ 1} =
      rounds l ⁻¹' (Set.univ ×ˢ (Set.univ ×ˢ {x | χ x ≠ 1})) := by
    ext ω
    simp
  rw [hset, ← Measure.map_apply (hrun.measurable l) MeasurableSet.of_discrete, hrun.law, roundLaw,
    Measure.prod_prod, measure_univ, one_mul, pickLaw_bad hU χ (rangeSize_pos hc l)]

/-- In a run, step 5 picks each `k ∈ {1, …, M}` with probability `1/M`. -/
theorem prob_pick {c : ℝ} {U : Op n} {χ : Qubits n → Fin 2} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {rounds : ℕ → Ω → Round n} (hrun : IsRun c U χ P rounds)
    (hU : U ∈ unitaryGroup (Qubits n) ℂ) (hc : 1 < c) (l k : ℕ)
    (hk : k ∈ Finset.Icc 1 (rangeSize c l)) :
    P {ω | (rounds l ω).2.1 = k} = (rangeSize c l : ℝ≥0∞)⁻¹ := by
  have := bornLaw_isProb (norm_attemptState hU χ 0)
  have : ∀ j, IsProbabilityMeasure (bornLaw (attemptState U χ j)) := fun j =>
    bornLaw_isProb (norm_attemptState hU χ j)
  have := pickLaw_isProb hU χ (rangeSize_pos hc l)
  have hset : {ω | (rounds l ω).2.1 = k} =
      rounds l ⁻¹' (Set.univ ×ˢ ({k} ×ˢ Set.univ)) := by
    ext ω
    simp
  have hj : ∀ j : ℕ, ((Measure.dirac j).prod (bornLaw (attemptState U χ j)))
      (({k} : Set ℕ) ×ˢ Set.univ) = if j = k then 1 else 0 := fun j => by
    rw [Measure.prod_prod, measure_univ, mul_one, Measure.dirac_apply]
    by_cases h : j = k <;> simp [h]
  rw [hset, ← Measure.map_apply (hrun.measurable l) MeasurableSet.of_discrete, hrun.law, roundLaw,
    Measure.prod_prod, measure_univ, one_mul]
  simp only [pickLaw, Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, hj]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [hjk]
  · intro hk'
    exact absurd hk hk'

section Cost

variable {χ : Qubits n → Fin 2} {Ω : Type*} {rounds : ℕ → Ω → Round n}

/-- A run that stops in its first round costs exactly that round. -/
theorem cost_first_round {ω : Ω} (h : ω ∈ stopEvent χ rounds 0) :
    cost χ rounds ω = roundCost χ (rounds 0 ω) := by
  have hhalt : haltRound χ rounds ω ≤ ((0 + 1 : ℕ) : ℕ∞) := runsUntil_le _ h
  rw [cost, tsum_eq_single 0]
  · have hlt : ((0 : ℕ) : ℕ∞) < haltRound χ rounds ω := by
      rw [haltRound, lt_runsUntil_iff]
      intro i hi
      exact absurd hi (Nat.not_lt_zero i)
    rw [ite_eq_left hlt]
  · intro l hl
    refine ite_eq_right fun hlt => ?_
    have h1 : (l : ℕ∞) < ((0 + 1 : ℕ) : ℕ∞) := lt_of_lt_of_le hlt hhalt
    rw [Nat.cast_lt] at h1
    omega

/-- If step 3 of the first round is good, the run applies `𝒜` once and outputs that outcome. -/
theorem stop_at_step_three {ω : Ω} (h : χ (rounds 0 ω).1 = 1) :
    cost χ rounds ω = 1 ∧ output χ rounds ω = some (rounds 0 ω).1 := by
  classical
  have hs : ω ∈ stopEvent χ rounds 0 := Or.inl h
  have hex : ∃ l, ω ∈ stopEvent χ rounds l := ⟨0, hs⟩
  refine ⟨?_, ?_⟩
  · rw [cost_first_round hs, roundCost, applications_aaProgram, ite_eq_left h]
    norm_num
  · unfold output
    rw [dite_eq_left hex]
    have hfind : Nat.find hex = 0 := (Nat.find_eq_zero hex).2 hs
    simp only [hfind, h, ite_true]

/-- If step 3 of the first round is bad and step 7 is good, the run applies `𝒜` and `𝒜⁻¹`
`2j + 2` times and outputs step 7's outcome. -/
theorem stop_at_step_seven {ω : Ω} (h3 : χ (rounds 0 ω).1 ≠ 1) (h7 : χ (rounds 0 ω).2.2 = 1) :
    cost χ rounds ω = 2 * ((rounds 0 ω).2.1 : ℝ≥0∞) + 2 ∧
      output χ rounds ω = some (rounds 0 ω).2.2 := by
  classical
  have hs : ω ∈ stopEvent χ rounds 0 := Or.inr h7
  have hex : ∃ l, ω ∈ stopEvent χ rounds l := ⟨0, hs⟩
  refine ⟨?_, ?_⟩
  · rw [cost_first_round hs, roundCost, applications_aaProgram, applications_aaProgram,
      ite_eq_right h3]
    push_cast
    ring
  · unfold output
    rw [dite_eq_left hex]
    have hfind : Nat.find hex = 0 := (Nat.find_eq_zero hex).2 hs
    simp only [hfind, h3, ite_false]

end Cost

/-! ## The deterministic schedule of AA-4 (a local derivation; not a claim of any source) -/

/-- The trigonometry of AA-4 at `θ = π/3`, `a = 3/4`: the probability `sin²((2j + 1)θ)` is `0` at
`j = 4^r` and `3/4` at `j = 2·4^r`. This is not in BHMT, BBHT or HHL, and it is not in `Statement`;
`items/AAUNK/ITEM.md` (R11) records it as a local derivation. -/
theorem schedule_angles (r : ℕ) :
    Real.sin ((2 * ((4 ^ r : ℕ) : ℝ) + 1) * (Real.pi / 3)) ^ 2 = 0 ∧
      Real.sin ((2 * ((2 * 4 ^ r : ℕ) : ℝ) + 1) * (Real.pi / 3)) ^ 2 = 3 / 4 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 4 ^ r = 3 * k + 1 := by
    induction r with
    | zero => exact ⟨0, rfl⟩
    | succ r ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨4 * k + 1, by rw [pow_succ, hk]; ring⟩
  constructor
  · have : (2 * ((4 ^ r : ℕ) : ℝ) + 1) * (Real.pi / 3) = ((2 * k + 1 : ℕ) : ℝ) * Real.pi := by
      rw [hk]
      push_cast
      ring
    rw [this, Real.sin_nat_mul_pi]
    norm_num
  · have : (2 * ((2 * 4 ^ r : ℕ) : ℝ) + 1) * (Real.pi / 3) =
        2 * Real.pi / 3 + ((4 * k + 1 : ℕ) : ℝ) * Real.pi := by
      rw [hk]
      push_cast
      ring
    rw [this, Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
    have h2 : Real.sin (2 * Real.pi / 3) = Real.sin (Real.pi / 3) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]
    rw [h2, Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

/-! ## BHMT's printed Eq. (9) fails on QSearch's schedule -/

/-- QSearch reaches `M = 4`: `c = 3/2`, BHMT's `l = 3`, our round `2`. -/
theorem rangeSize_three_halves : rangeSize (3 / 2) 2 = 4 := by
  rw [rangeSize, Nat.ceil_eq_iff (by norm_num)]
  norm_num

lemma sin_rec (x θ : ℝ) :
    Real.sin (x + 2 * θ) = 2 * Real.sin x * Real.cos (2 * θ) - Real.sin (x - 2 * θ) := by
  rw [Real.sin_add, Real.sin_sub]
  ring

/-- At `a = 7/10` the average over `j ∈ {1, …, 4}` is `1537543/3906250 ≈ 0.3936`. -/
theorem average_at_four (θ : ℝ) (hθ : Real.sin θ ^ 2 = 7 / 10) :
    ∑ j ∈ Finset.Icc 1 4, (1 / ((4 : ℕ) : ℝ)) * Real.sin ((2 * ((j : ℕ) : ℝ) + 1) * θ) ^ 2 =
      1537543 / 3906250 := by
  have hc : Real.cos (2 * θ) = -2 / 5 := by
    rw [Real.cos_two_mul, Real.cos_sq']
    rw [hθ]
    norm_num
  have h1 : Real.sin (3 * θ) = 1 / 5 * Real.sin θ := by
    have := sin_rec θ θ
    rw [show θ + 2 * θ = 3 * θ by ring, show θ - 2 * θ = -θ by ring, Real.sin_neg, hc] at this
    rw [this]
    ring
  have h2 : Real.sin (5 * θ) = -29 / 25 * Real.sin θ := by
    have := sin_rec (3 * θ) θ
    rw [show 3 * θ + 2 * θ = 5 * θ by ring, show 3 * θ - 2 * θ = θ by ring, hc, h1] at this
    rw [this]
    ring
  have h3 : Real.sin (7 * θ) = 91 / 125 * Real.sin θ := by
    have := sin_rec (5 * θ) θ
    rw [show 5 * θ + 2 * θ = 7 * θ by ring, show 5 * θ - 2 * θ = 3 * θ by ring, hc, h1, h2] at this
    rw [this]
    ring
  have h4 : Real.sin (9 * θ) = 361 / 625 * Real.sin θ := by
    have := sin_rec (7 * θ) θ
    rw [show 7 * θ + 2 * θ = 9 * θ by ring, show 7 * θ - 2 * θ = 5 * θ by ring, hc, h2, h3] at this
    rw [this]
    ring
  have hsum : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.Icc 1 4, f j = f 1 + f 2 + f 3 + f 4 := fun f => by
    simp [Finset.sum_Icc_succ_top]
  have e1 : (2 * ((1 : ℕ) : ℝ) + 1) * θ = 3 * θ := by push_cast; ring
  have e2 : (2 * ((2 : ℕ) : ℝ) + 1) * θ = 5 * θ := by push_cast; ring
  have e3 : (2 * ((3 : ℕ) : ℝ) + 1) * θ = 7 * θ := by push_cast; ring
  have e4 : (2 * ((4 : ℕ) : ℝ) + 1) * θ = 9 * θ := by push_cast; ring
  have e : ∀ q : ℝ, (q * Real.sin θ) ^ 2 = q ^ 2 * (7 / 10) := fun q => by rw [mul_pow, hθ]
  rw [hsum, e1, e2, e3, e4, h1, h2, h3, h4, e, e, e, e]
  norm_num

/-- **The printed Eq. (9) fails at `a = 7/10`, `M = 4`**: the average is below
`(1/2)(1 − 1/(2M√a))`. -/
theorem eq9_false_at_four (θ : ℝ) (hθ : Real.sin θ ^ 2 = 7 / 10) :
    ∑ j ∈ Finset.Icc 1 4, (1 / ((4 : ℕ) : ℝ)) * Real.sin ((2 * ((j : ℕ) : ℝ) + 1) * θ) ^ 2 <
      1 / 2 * (1 - 1 / (2 * ((4 : ℕ) : ℝ) * Real.sqrt (7 / 10))) := by
  rw [average_at_four θ hθ]
  have hroot : (0.83 : ℝ) ≤ Real.sqrt (7 / 10) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have hdiv : 1 / (2 * ((4 : ℕ) : ℝ) * Real.sqrt (7 / 10)) ≤ 1 / (2 * 4 * 0.83) := by
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast
    linarith
  norm_num at hdiv ⊢
  linarith

/-- **The printed Eq. (9) is false for QSearch itself**: an `𝒜` with `a = 7/10`, and step 7's
probability at `M = 4`, the range of round `2` for `c = 3/2`. -/
theorem printed_eq9_false :
    ∃ θ : ℝ, AA.Sanity.exU θ ∈ unitaryGroup (Qubits 1) ℂ ∧
      goodProb AA.Sanity.exχ (act (AA.Sanity.exU θ) (ket 0)) = 7 / 10 ∧
      stepSevenProb (AA.Sanity.exU θ) AA.Sanity.exχ (rangeSize (3 / 2) 2) <
        1 / 2 * (1 - 1 / (2 * (rangeSize (3 / 2) 2 : ℝ) *
          Real.sqrt (goodProb AA.Sanity.exχ (act (AA.Sanity.exU θ) (ket 0))))) := by
  obtain ⟨θ, hU, h0, h1, hs, hθ0, hθ1, hp⟩ :=
    AA.Sanity.measureAfter_hyps (7 / 10) (by norm_num) (by norm_num)
  refine ⟨θ, hU, hp, ?_⟩
  rw [hp, rangeSize_three_halves]
  have hsin : Real.sin θ ^ 2 = 7 / 10 := hs.trans hp
  refine lt_of_eq_of_lt ?_ (eq9_false_at_four θ hsin)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [attemptState, measureAfter_proof 1 _ _ hU h0 h1 θ hs hθ0 hθ1 j]

end

end QCertBench.AAUNK.Sanity
