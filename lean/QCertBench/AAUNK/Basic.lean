import QCertBench.AAUNK.Statement
import QCertBench.AA.Main

/-!
# AAUNK: the programs and the law of one round

* `applications_aaProgram`: `Q^j 𝒜` costs `2j + 1` applications of `𝒜` and `𝒜⁻¹`.
* `norm_attemptState`: every attempt leaves a unit vector, so `bornLaw`, `pickLaw` and `roundLaw`
  are probability measures.
* `bornLaw_good`, `bornLaw_bad`: measuring gives a good outcome with `AA.goodProb`.
* `roundLaw_fail`: a round fails with probability `failProb = (1 − a)(1 − stepSevenProb)`.
* `lintegral_roundCost_le`: a round costs at most `M + 3` in expectation.
* `one_le_lintegral_roundCost`, `mul_le_lintegral_roundCost`: and at least `1` and `(1 − a)(M + 2)`.
-/

namespace QCertBench.AAUNK

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AA Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

variable {n : ℕ}

/-! ## The programs -/

/-- `aaProgram n j` applies `𝒜` and `𝒜⁻¹` `2j + 1` times. -/
theorem applications_aaProgram (j : ℕ) : applications (aaProgram n j) = 2 * j + 1 := by
  rw [applications, calls_aaProgram_A_fwd, calls_aaProgram_A_inv]
  ring

private lemma refl0_ket' (x : Qubits n) :
    act (refl0 n) (ket x) = if x = 0 then -ket x else ket x := by
  rw [refl0, act_sub, act_one, act_smul, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply,
    act_proj, ket_apply]
  by_cases h : x = 0
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, one_smul, two_smul]
    abel
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_smul, smul_zero, sub_zero]

lemma refl0_mem_unitaryGroup : refl0 n ∈ unitaryGroup (Qubits n) ℂ := by
  have h : refl0 n = phaseOracle (fun x : Qubits n => if x = 0 then 1 else 0) := by
    refine op_ext fun y => ?_
    rw [refl0_ket', act_phaseOracle_ket]
    by_cases hy : y = 0
    · simp [hy]
    · simp [hy]
  rw [h]
  exact phaseOracle_mem_unitaryGroup _

lemma iterProg_mem_unitaryGroup {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (χ : Qubits n → Fin 2) : (iterProg n).eval (boxes U χ) ∈ unitaryGroup (Qubits n) ℂ := by
  have hUd : Uᴴ ∈ unitaryGroup (Qubits n) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hU
  have hA : U * refl0 n * Uᴴ * phaseOracle χ ∈ unitaryGroup (Qubits n) ℂ :=
    mul_mem (mul_mem (mul_mem hU refl0_mem_unitaryGroup) hUd) (phaseOracle_mem_unitaryGroup χ)
  rw [eval_iterProg]
  rw [mem_unitaryGroup_iff] at hA ⊢
  rw [star_neg, neg_mul_neg]
  exact hA

/-- The state of every attempt is a unit vector. -/
theorem norm_attemptState {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    (j : ℕ) : ‖attemptState U χ j‖ = 1 := by
  rw [attemptState, Program.run_eq, eval_aaProgram, act_mul_apply,
    norm_act_unitary (pow_mem (iterProg_mem_unitaryGroup hU χ) j), norm_act_ket_zero hU]

/-- Step 3's state is `𝒜|0⟩`. -/
lemma attemptState_zero {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2) :
    attemptState U χ 0 = act U (ket 0) := by
  rw [attemptState, run_aaProgram hU]
  rfl

/-! ## Born's rule -/

lemma bornLaw_apply_univ (φ : State n) :
    bornLaw φ Set.univ = ENNReal.ofReal (‖φ‖ ^ 2) := by
  simp only [bornLaw, Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  simp_rw [prob_measProj_refl]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, EuclideanSpace.norm_sq_eq]

/-- `bornLaw φ` is a probability measure for a unit vector `φ`. -/
theorem bornLaw_isProb {φ : State n} (h : ‖φ‖ = 1) : IsProbabilityMeasure (bornLaw φ) :=
  ⟨by rw [bornLaw_apply_univ, h]; simp⟩

/-- Measuring gives a good outcome with probability `AA.goodProb`. -/
theorem bornLaw_good (φ : State n) (χ : Qubits n → Fin 2) :
    bornLaw φ {x | χ x = 1} = ENNReal.ofReal (goodProb χ φ) := by
  have hnn : ∀ x, 0 ≤ prob (measProj (Function.Embedding.refl (Fin n))) φ x := fun x =>
    sq_nonneg _
  simp only [bornLaw, Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply]
  rw [goodProb, ENNReal.ofReal_sum_of_nonneg fun x _ => hnn x, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : χ x = 1 <;> simp [h, Set.indicator]

lemma goodProb_le_one {φ : State n} (h : ‖φ‖ = 1) (χ : Qubits n → Fin 2) : goodProb χ φ ≤ 1 := by
  have := bornLaw_isProb h
  have h2 := prob_le_one (μ := bornLaw φ) (s := {x | χ x = 1})
  rw [bornLaw_good] at h2
  exact ENNReal.ofReal_le_one.1 h2

/-- Measuring gives a bad outcome with probability `1 − AA.goodProb`. -/
theorem bornLaw_bad {φ : State n} (h : ‖φ‖ = 1) (χ : Qubits n → Fin 2) :
    bornLaw φ {x | χ x ≠ 1} = ENNReal.ofReal (1 - goodProb χ φ) := by
  have := bornLaw_isProb h
  have hc : {x | χ x ≠ 1} = {x | χ x = 1}ᶜ := rfl
  rw [hc, prob_compl_eq_one_sub (MeasurableSet.of_discrete), bornLaw_good,
    ENNReal.ofReal_sub 1 (goodProb_nonneg χ φ), ENNReal.ofReal_one]

/-! ## The laws are probability measures -/

/-- `pickLaw` is a probability measure for a positive range. -/
theorem pickLaw_isProb {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    {M : ℕ} (hM : 0 < M) : IsProbabilityMeasure (pickLaw U χ M) := by
  constructor
  have : ∀ j, IsProbabilityMeasure (bornLaw (attemptState U χ j)) := fun j =>
    bornLaw_isProb (norm_attemptState hU χ j)
  have hprod : ∀ j : ℕ, ((Measure.dirac j).prod (bornLaw (attemptState U χ j))) Set.univ = 1 :=
    fun j => measure_univ
  simp only [pickLaw, Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, hprod, mul_one, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hM.ne') (ENNReal.natCast_ne_top M)

lemma rangeSize_pos {c : ℝ} (hc : 1 < c) (l : ℕ) : 0 < rangeSize c l :=
  Nat.ceil_pos.mpr (pow_pos (by linarith) _)

/-- `roundLaw` is a probability measure, for a unitary `𝒜` and `1 < c`. -/
theorem roundLaw_isProb {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    {c : ℝ} (hc : 1 < c) (l : ℕ) : IsProbabilityMeasure (roundLaw U χ c l) := by
  have := bornLaw_isProb (norm_attemptState hU χ 0)
  have := pickLaw_isProb hU χ (rangeSize_pos hc l)
  rw [roundLaw]
  infer_instance

/-! ## The probability that a round fails -/

/-- The outcomes of a round that does not stop the run: step 3's and step 7's are both bad. -/
def failSet (χ : Qubits n → Fin 2) : Set (Round n) :=
  {x | χ x ≠ 1} ×ˢ (Set.univ ×ˢ {x | χ x ≠ 1})

/-- The probability that a round with range `M` does not stop the run. -/
def failProb (U : Op n) (χ : Qubits n → Fin 2) (M : ℕ) : ℝ :=
  (1 - goodProb χ (act U (ket 0))) * (1 - stepSevenProb U χ M)

lemma one_sub_stepSevenProb (U : Op n) (χ : Qubits n → Fin 2) {M : ℕ} (hM : 0 < M) :
    1 - stepSevenProb U χ M =
      ∑ j ∈ Finset.Icc 1 M, (1 / (M : ℝ)) * (1 - goodProb χ (attemptState U χ j)) := by
  have hone : ∑ _j ∈ Finset.Icc 1 M, (1 / (M : ℝ)) = 1 := by
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    field_simp
  simp_rw [mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, hone, stepSevenProb]

lemma stepSevenProb_nonneg (U : Op n) (χ : Qubits n → Fin 2) (M : ℕ) :
    0 ≤ stepSevenProb U χ M :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (goodProb_nonneg _ _)

lemma stepSevenProb_le_one {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    {M : ℕ} (hM : 0 < M) : stepSevenProb U χ M ≤ 1 := by
  have h := one_sub_stepSevenProb U χ hM
  have h2 : 0 ≤ 1 - stepSevenProb U χ M := by
    rw [h]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
      (sub_nonneg.2 (goodProb_le_one (norm_attemptState hU χ j) χ))
  linarith

lemma mul_le_one_of_le {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_mul_of_nonneg_right hx hy0).trans (by rwa [one_mul])

lemma failProb_nonneg {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    {M : ℕ} (hM : 0 < M) : 0 ≤ failProb U χ M :=
  mul_nonneg (sub_nonneg.2 (goodProb_le_one (norm_act_ket_zero hU) χ))
    (sub_nonneg.2 (stepSevenProb_le_one hU χ hM))

lemma failProb_le_one {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    {M : ℕ} (hM : 0 < M) : failProb U χ M ≤ 1 := by
  have h1 := goodProb_nonneg χ (act U (ket 0))
  have h2 := goodProb_le_one (norm_act_ket_zero hU) χ
  have h3 := stepSevenProb_nonneg U χ M
  have h4 := stepSevenProb_le_one hU χ hM
  exact mul_le_one_of_le (by linarith) (by linarith) (by linarith)

lemma pickLaw_bad {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    {M : ℕ} (hM : 0 < M) :
    pickLaw U χ M (Set.univ ×ˢ {x | χ x ≠ 1}) = ENNReal.ofReal (1 - stepSevenProb U χ M) := by
  have : ∀ j, IsProbabilityMeasure (bornLaw (attemptState U χ j)) := fun j =>
    bornLaw_isProb (norm_attemptState hU χ j)
  have hj : ∀ j : ℕ, ((Measure.dirac j).prod (bornLaw (attemptState U χ j)))
      (Set.univ ×ˢ {x | χ x ≠ 1}) = ENNReal.ofReal (1 - goodProb χ (attemptState U χ j)) := fun j => by
    rw [Measure.prod_prod, measure_univ, one_mul, bornLaw_bad (norm_attemptState hU χ j)]
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  simp only [pickLaw, Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, hj]
  rw [one_sub_stepSevenProb U χ hM, ENNReal.ofReal_sum_of_nonneg fun j _ =>
    mul_nonneg (by positivity) (sub_nonneg.2 (goodProb_le_one (norm_attemptState hU χ j) χ))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_mul (by positivity), one_div, ENNReal.ofReal_inv_of_pos hM0,
    ENNReal.ofReal_natCast]

/-- A round fails with probability `failProb`. -/
theorem roundLaw_fail {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    {c : ℝ} (hc : 1 < c) (l : ℕ) :
    roundLaw U χ c l (failSet χ) = ENNReal.ofReal (failProb U χ (rangeSize c l)) := by
  have := pickLaw_isProb hU χ (rangeSize_pos hc l)
  rw [roundLaw, failSet, Measure.prod_prod, bornLaw_bad (norm_attemptState hU χ 0),
    pickLaw_bad hU χ (rangeSize_pos hc l), attemptState_zero hU, failProb,
    ENNReal.ofReal_mul (sub_nonneg.2 (goodProb_le_one (norm_act_ket_zero hU) χ))]

/-! ## The expected cost of a round -/

lemma roundCost_le (χ : Qubits n → Fin 2) (r : Round n) :
    (roundCost χ r : ℝ≥0∞) ≤ 2 + 2 * (r.2.1 : ℝ≥0∞) := by
  have h : roundCost χ r ≤ 2 + 2 * r.2.1 := by
    rw [roundCost, applications_aaProgram, applications_aaProgram]
    split_ifs <;> omega
  exact_mod_cast h

lemma sum_two_add (M : ℕ) : ∑ j ∈ Finset.Icc 1 M, (2 + 2 * j) = M * (M + 3) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

lemma lintegral_pick {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    {M : ℕ} (hM : 0 < M) :
    ∫⁻ q, (2 + 2 * (q.1 : ℝ≥0∞)) ∂pickLaw U χ M = M + 3 := by
  have : ∀ j, IsProbabilityMeasure (bornLaw (attemptState U χ j)) := fun j =>
    bornLaw_isProb (norm_attemptState hU χ j)
  have hj : ∀ j : ℕ, ∫⁻ q, (2 + 2 * (q.1 : ℝ≥0∞))
      ∂(Measure.dirac j).prod (bornLaw (attemptState U χ j)) = ((2 + 2 * j : ℕ) : ℝ≥0∞) := fun j => by
    rw [Measure.dirac_prod, lintegral_map (Measurable.of_discrete) measurable_prodMk_left]
    simp
  rw [pickLaw, lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure, hj, smul_eq_mul]
  rw [← Finset.mul_sum, ← Nat.cast_sum, sum_two_add, Nat.cast_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hM.ne') (ENNReal.natCast_ne_top M), one_mul]
  push_cast
  rfl

/-- A round with range `M` costs at most `M + 3` in expectation. -/
theorem lintegral_roundCost_le {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (χ : Qubits n → Fin 2) {c : ℝ} (hc : 1 < c) (l : ℕ) :
    ∫⁻ r, (roundCost χ r : ℝ≥0∞) ∂roundLaw U χ c l ≤ (rangeSize c l : ℝ≥0∞) + 3 := by
  have := bornLaw_isProb (norm_attemptState hU χ 0)
  have := pickLaw_isProb hU χ (rangeSize_pos hc l)
  calc ∫⁻ r, (roundCost χ r : ℝ≥0∞) ∂roundLaw U χ c l
      ≤ ∫⁻ r : Round n, (2 + 2 * (r.2.1 : ℝ≥0∞)) ∂roundLaw U χ c l :=
        lintegral_mono fun r => roundCost_le χ r
    _ = (rangeSize c l : ℝ≥0∞) + 3 := by
        rw [roundLaw, lintegral_prod _ (Measurable.of_discrete).aemeasurable]
        simp_rw [lintegral_pick hU χ (rangeSize_pos hc l)]
        simp

/-! ## Lower bounds on the cost of a round -/

/-- A round costs at least one application in the mean. -/
theorem one_le_lintegral_roundCost {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (χ : Qubits n → Fin 2) {c : ℝ} (hc : 1 < c) (l : ℕ) :
    1 ≤ ∫⁻ r, (roundCost χ r : ℝ≥0∞) ∂roundLaw U χ c l := by
  have := roundLaw_isProb hU χ hc l
  calc (1 : ℝ≥0∞) = ∫⁻ _r, 1 ∂roundLaw U χ c l := by simp
    _ ≤ ∫⁻ r, (roundCost χ r : ℝ≥0∞) ∂roundLaw U χ c l := lintegral_mono fun r => by
        have h : 1 ≤ roundCost χ r := by
          rw [roundCost, applications_aaProgram]
          omega
        have h2 : ((1 : ℕ) : ℝ≥0∞) ≤ (roundCost χ r : ℝ≥0∞) := Nat.cast_le.2 h
        simpa using h2

lemma sum_two_mul_add_one (M : ℕ) : ∑ j ∈ Finset.Icc 1 M, (2 * j + 1) = M * (M + 2) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

lemma lintegral_pick_odd {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    {M : ℕ} (hM : 0 < M) :
    ∫⁻ q, (2 * (q.1 : ℝ≥0∞) + 1) ∂pickLaw U χ M = M + 2 := by
  have : ∀ j, IsProbabilityMeasure (bornLaw (attemptState U χ j)) := fun j =>
    bornLaw_isProb (norm_attemptState hU χ j)
  have hj : ∀ j : ℕ, ∫⁻ q, (2 * (q.1 : ℝ≥0∞) + 1)
      ∂(Measure.dirac j).prod (bornLaw (attemptState U χ j)) = ((2 * j + 1 : ℕ) : ℝ≥0∞) := fun j => by
    rw [Measure.dirac_prod, lintegral_map (Measurable.of_discrete) measurable_prodMk_left]
    simp
  rw [pickLaw, lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure, hj, smul_eq_mul]
  rw [← Finset.mul_sum, ← Nat.cast_sum, sum_two_mul_add_one, Nat.cast_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hM.ne') (ENNReal.natCast_ne_top M), one_mul]
  push_cast
  rfl

/-- If step 3 fails, which has probability `1 − a`, a round costs `2j + 1` more; so its mean cost is
at least `(1 − a)(M + 2)`. -/
theorem mul_le_lintegral_roundCost {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (χ : Qubits n → Fin 2) {c : ℝ} (hc : 1 < c) (l : ℕ) :
    ENNReal.ofReal (1 - goodProb χ (attemptState U χ 0)) * ((rangeSize c l : ℝ≥0∞) + 2) ≤
      ∫⁻ r, (roundCost χ r : ℝ≥0∞) ∂roundLaw U χ c l := by
  have := bornLaw_isProb (norm_attemptState hU χ 0)
  have := pickLaw_isProb hU χ (rangeSize_pos hc l)
  have hB : MeasurableSet {x : Qubits n | χ x ≠ 1} := MeasurableSet.of_discrete
  have hle : ∀ r : Round n, {x | χ x ≠ 1}.indicator (fun _ => (1 : ℝ≥0∞)) r.1 *
      (2 * (r.2.1 : ℝ≥0∞) + 1) ≤ (roundCost χ r : ℝ≥0∞) := fun r => by
    by_cases h : χ r.1 = 1
    · rw [Set.indicator_of_notMem (by simpa using h), zero_mul]
      exact zero_le
    · rw [Set.indicator_of_mem (by simpa using h), one_mul]
      have hn : 2 * r.2.1 + 1 ≤ roundCost χ r := by
        rw [roundCost, applications_aaProgram, ite_eq_right h, applications_aaProgram]
        omega
      exact_mod_cast hn
  calc ENNReal.ofReal (1 - goodProb χ (attemptState U χ 0)) * ((rangeSize c l : ℝ≥0∞) + 2)
      = ∫⁻ r : Round n, {x | χ x ≠ 1}.indicator (fun _ => (1 : ℝ≥0∞)) r.1 *
          (2 * (r.2.1 : ℝ≥0∞) + 1) ∂roundLaw U χ c l := by
        rw [roundLaw, lintegral_prod _ (Measurable.of_discrete).aemeasurable]
        simp_rw [lintegral_const_mul _ (Measurable.of_discrete (f := fun q : ℕ × Qubits n =>
          2 * (q.1 : ℝ≥0∞) + 1)), lintegral_pick_odd hU χ (rangeSize_pos hc l)]
        rw [lintegral_mul_const _ (Measurable.of_discrete), lintegral_indicator_const hB, one_mul,
          bornLaw_bad (norm_attemptState hU χ 0)]
    _ ≤ ∫⁻ r, (roundCost χ r : ℝ≥0∞) ∂roundLaw U χ c l := lintegral_mono hle

end

end QCertBench.AAUNK
