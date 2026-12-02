import QCertBench.GAPPEDPE.Vote
import QCertBench.MEDIAN.Main

/-!
# GAPPEDPE: the decision and the vote's error

* `turn`: CKS's phase `θ ∈ [−1, 1]` (radians) as item QPE's phase in `[0, 1)` (turns); `circDist_turn`.
* `not_isLarge_of_small`, `isLarge_of_large`: an estimate within `2^{-n}` of the phase decides correctly, since
  `2^{-n} ≤ φ/(8π)` (CKS's "precision `φ/2`", with a margin).
* `fail_le`: one run errs with probability at most `1/4` (item QPE's `Amplified`, CEMM App. C).
* `vote_tail`: at least half of `R` independent runs err with probability at most `exp(−R/8)` (item MEDIAN's
  `prob_half_far_le`, on the product of `R` copies of a run's Born law); `blocksEquiv` identifies `P`'s labels with
  the `R` estimates.
-/

namespace QCertBench.GAPPEDPE

open QCertBench.CIRCUIT QCertBench.QPE MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

noncomputable section

/-! ## Phases in turns -/

/-- CKS's phase `θ` (radians) in turns, in `[0, 1)` for `θ ∈ [−1, 1]`. -/
def turn (θ : ℝ) : ℝ :=
  if 0 ≤ θ then θ / (2 * Real.pi) else θ / (2 * Real.pi) + 1

lemma exp_turn (θ : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (turn θ : ℂ)) = Complex.exp ((θ : ℂ) * Complex.I) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  unfold turn
  split_ifs
  · congr 1
    push_cast
    field_simp
  · push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((θ : ℂ) / (2 * Real.pi) + 1) =
      (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by field_simp, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]

lemma turn_bounds {θ : ℝ} (h1 : -1 ≤ θ) (h2 : θ ≤ 1) : 0 ≤ turn θ ∧ turn θ < 1 := by
  have hpi := Real.pi_gt_three
  unfold turn
  split_ifs with h
  · exact ⟨div_nonneg h (by positivity), by rw [div_lt_one (by positivity)]; linarith⟩
  · constructor
    · have : -1 / (2 * Real.pi) ≤ θ / (2 * Real.pi) := div_le_div_of_nonneg_right h1 (by positivity)
      have : (-1) / (2 * Real.pi) > -1 := by rw [gt_iff_lt, lt_div_iff₀ (by positivity)]; linarith
      linarith
    · have : θ / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (not_le.1 h) (by positivity)
      linarith

lemma circDist_turn {θ : ℝ} (h1 : -1 ≤ θ) (h2 : θ ≤ 1) : circDist (turn θ) = |θ| / (2 * Real.pi) := by
  have hpi := Real.pi_gt_three
  have hsmall : |θ / (2 * Real.pi)| < 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_lt_iff₀ (by positivity)]
    have : |θ| ≤ 1 := abs_le.2 ⟨h1, h2⟩
    linarith
  have hr : round (θ / (2 * Real.pi)) = 0 := by
    rw [round_eq_zero_iff]
    exact ⟨by linarith [neg_abs_le (θ / (2 * Real.pi))], lt_of_le_of_lt (le_abs_self _) hsmall⟩
  unfold circDist turn
  split_ifs with h
  · rw [hr, Int.cast_zero, sub_zero, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  · rw [round_add_one, hr, Int.cast_add, Int.cast_zero, Int.cast_one, zero_add, add_sub_cancel_right,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-! ## The circle -/

lemma circDist_le_add (a b : ℝ) : circDist a ≤ circDist b + circDist (a - b) := by
  unfold circDist
  calc |a - round a| ≤ |a - ((round b + round (a - b) : ℤ) : ℝ)| := round_le a _
    _ = |(b - round b) + ((a - b) - round (a - b))| := by push_cast; ring_nf
    _ ≤ |b - round b| + |(a - b) - round (a - b)| := abs_add_le _ _

lemma circDist_neg (r : ℝ) : circDist (-r) = circDist r := by
  unfold circDist
  apply le_antisymm
  · calc |-r - round (-r)| ≤ |-r - ((-round r : ℤ) : ℝ)| := round_le _ _
      _ = |r - round r| := by push_cast; rw [← abs_neg]; ring_nf
  · calc |r - round r| ≤ |r - ((-round (-r) : ℤ) : ℝ)| := round_le _ _
      _ = |-r - round (-r)| := by push_cast; rw [← abs_neg]; ring_nf

/-- `2^{-n} ≤ φ/(8π)`. -/
lemma inv_two_pow_precBits {φ : ℝ} (hφ : 0 < φ) : 1 / 2 ^ precBits φ ≤ φ / (8 * Real.pi) := by
  have hpi := Real.pi_pos
  have hx : 0 < 8 * Real.pi / φ := by positivity
  have h : 8 * Real.pi / φ ≤ (2 : ℝ) ^ precBits φ := by
    calc 8 * Real.pi / φ = (2 : ℝ) ^ Real.logb 2 (8 * Real.pi / φ) := (Real.rpow_logb (by norm_num)
          (by norm_num) hx).symm
      _ ≤ (2 : ℝ) ^ (precBits φ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ precBits φ := Real.rpow_natCast 2 _
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [div_le_iff₀ hφ] at h
  linarith

/-! ## The decision -/

/-- **A good estimate of a small phase says "small"** (`|θ| ≤ φ`). -/
theorem not_isLarge_of_small {φ θ : ℝ} (hφ : 0 < φ) (h1 : -1 ≤ θ) (h2 : θ ≤ 1) (hθ : |θ| ≤ φ)
    {m : ℕ} (x : Qubits m)
    (hx : circDist (toNat x / 2 ^ m - turn θ) ≤ 1 / 2 ^ precBits φ) : ¬ isLarge φ x := by
  have hpi := Real.pi_pos
  have hp := inv_two_pow_precBits hφ
  have ht := circDist_le_add (toNat x / 2 ^ m) (turn θ)
  rw [circDist_turn h1 h2] at ht
  unfold isLarge
  rw [not_le]
  have h3 : |θ| / (2 * Real.pi) ≤ φ / (2 * Real.pi) := div_le_div_of_nonneg_right hθ (by positivity)
  have h4 : φ / (2 * Real.pi) + φ / (8 * Real.pi) < 3 * φ / (4 * Real.pi) := by
    field_simp
    nlinarith
  linarith

/-- **A good estimate of a large phase says "large"** (`2φ ≤ |θ| ≤ 1`). -/
theorem isLarge_of_large {φ θ : ℝ} (hφ : 0 < φ) (h1 : -1 ≤ θ) (h2 : θ ≤ 1) (hθ : 2 * φ ≤ |θ|)
    {m : ℕ} (x : Qubits m)
    (hx : circDist (toNat x / 2 ^ m - turn θ) ≤ 1 / 2 ^ precBits φ) : isLarge φ x := by
  have hpi := Real.pi_pos
  have hp := inv_two_pow_precBits hφ
  have ht := circDist_le_add (turn θ) (toNat x / 2 ^ m)
  rw [circDist_turn h1 h2, show turn θ - toNat x / 2 ^ m = -(toNat x / 2 ^ m - turn θ) by ring,
    circDist_neg] at ht
  unfold isLarge
  have h3 : 2 * φ / (2 * Real.pi) ≤ |θ| / (2 * Real.pi) := div_le_div_of_nonneg_right hθ (by positivity)
  have h4 : 3 * φ / (4 * Real.pi) + φ / (8 * Real.pi) < 2 * φ / (2 * Real.pi) := by
    field_simp
    nlinarith
  linarith

/-! ## One run -/

/-- **One run errs with probability at most `1/4`** (item QPE's `Amplified` with failure probability `1/4`): the
weight of the outcomes farther than `2^{-n}` from the phase is at most `1/4`. -/
theorem fail_le {q : ℕ} {U : Op q} {ψ : State q} {θ φ : ℝ} (hU : U ∈ unitaryGroup (Qubits q) ℂ)
    (hψ1 : ‖ψ‖ = 1) (hψ : act U ψ = Complex.exp ((θ : ℂ) * Complex.I) • ψ) (h1 : -1 ≤ θ) (h2 : θ ≤ 1)
    (F : Qubits (estBits φ) → Prop) [DecidablePred F]
    (hF : ∀ x, F x → 1 / 2 ^ precBits φ < circDist (toNat x / 2 ^ estBits φ - turn θ)) :
    ∑ x ∈ Finset.univ.filter F, ‖amp (estBits φ) (turn θ) (toNat x)‖ ^ 2 ≤ 1 / 4 := by
  have hset : Setup (estBits φ) q U (devOps (estBits φ) U) ψ (turn θ) :=
    ⟨hU, fun _ => rfl, by rw [hψ, exp_turn], (turn_bounds h1 h2).1, (turn_bounds h1 h2).2⟩
  have hA : 1 - 1 / 4 ≤ ∑ y ∈ Finset.univ.filter (fun y : Qubits (estBits φ) =>
      circDist (toNat y / 2 ^ estBits φ - turn θ) ≤ 1 / 2 ^ precBits φ),
        outcomeProb (estBits φ) q (devOps (estBits φ) U) ψ y :=
    amplified q (precBits φ) (1 / 4) (by norm_num) U (devOps (estBits φ) U) ψ (turn θ) hset hψ1
  simp only [outcomeProb_eq hset, hψ1, one_pow, mul_one] at hA
  have htot := sum_norm_amp_sq (m := estBits φ) (turn θ)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun y : Qubits (estBits φ) => circDist (toNat y / 2 ^ estBits φ - turn θ) ≤ 1 / 2 ^ precBits φ)]
    at htot
  have hsub : Finset.univ.filter F ⊆ Finset.univ.filter
      (fun y : Qubits (estBits φ) => ¬ circDist (toNat y / 2 ^ estBits φ - turn θ) ≤ 1 / 2 ^ precBits φ) :=
    fun x hx => by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, not_le.2 (hF x hx.2)⟩
  have := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun x : Qubits (estBits φ) => ‖amp (estBits φ) (turn θ) (toNat x)‖ ^ 2) hsub
    fun _ _ _ => sq_nonneg _
  linarith

/-! ## The `R` runs as a product -/

/-- `P`'s labels are the `R` estimates. -/
def blocksEquiv (R m : ℕ) : Qubits (R * m) ≃ (Fin R → Qubits m) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Fin 2))).trans (Equiv.curry _ _ _)

lemma blocksEquiv_apply {R m : ℕ} (w : Qubits (R * m)) (r : Fin R) : blocksEquiv R m w r = block r w := by
  funext i
  show w (finProdFinEquiv (r, i)) = w ⟨r * m + i, _⟩
  congr 1
  ext
  simp only [finProdFinEquiv, Equiv.coe_fn_mk]
  ring

/-- Born's law of one run's estimate: `x` with weight `‖a x‖²`. -/
def runLaw {m : ℕ} (a : Qubits m → ℂ) : Measure (Qubits m) :=
  ∑ x, ENNReal.ofReal (‖a x‖ ^ 2) • Measure.dirac x

lemma runLaw_apply {m : ℕ} (a : Qubits m → ℂ) (S : Set (Qubits m)) [DecidablePred (· ∈ S)] :
    runLaw a S = ∑ x ∈ Finset.univ.filter (· ∈ S), ENNReal.ofReal (‖a x‖ ^ 2) := by
  simp only [runLaw, Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ S <;> simp [hx]

/-- **The vote's error** (item MEDIAN's `prob_half_far_le`): if each run errs with weight at most `1/4`, at least
half of `R` runs err with weight at most `exp(−R/8)`. -/
theorem vote_tail {R m : ℕ} (hR : 0 < R) (a : Qubits m → ℂ) (ha : ∑ x, ‖a x‖ ^ 2 = 1)
    (F : Qubits m → Prop) [DecidablePred F] (hF : ∑ x ∈ Finset.univ.filter F, ‖a x‖ ^ 2 ≤ 1 / 4) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin R → Qubits m =>
        R ≤ 2 * (Finset.univ.filter fun r => F (ω r)).card), ∏ r, ‖a (ω r)‖ ^ 2 ≤
      Real.exp (-(R : ℝ) / 8) := by
  have hnn : ∀ x, 0 ≤ ‖a x‖ ^ 2 := fun x => sq_nonneg _
  have : IsProbabilityMeasure (runLaw a) := ⟨by
    rw [runLaw_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hnn x, ha, ENNReal.ofReal_one]⟩
  set P := Measure.pi fun _ : Fin R => runLaw a
  let X : Fin R → (Fin R → Qubits m) → ℝ := fun r ω => if F (ω r) then 1 else 0
  have hX : ∀ r, Measurable (X r) := fun r => Measurable.of_discrete
  have hind : iIndepFun X P :=
    iIndepFun_pi (X := fun _ x => if F x then (1 : ℝ) else 0) fun _ => Measurable.of_discrete.aemeasurable
  have hfar : ∀ r ω, (1 / 2 : ℝ) < |X r ω - 0| ↔ F (ω r) := by
    intro r ω
    simp only [X, sub_zero]
    split_ifs with h <;> norm_num [h]
  have hfail : ∀ r, P.real {ω | (1 / 2 : ℝ) < |X r ω - 0|} ≤ 1 / 4 := by
    intro r
    have hs : {ω | (1 / 2 : ℝ) < |X r ω - 0|} = (fun ω : Fin R → Qubits m => ω r) ⁻¹' {x | F x} := by
      ext ω
      exact hfar r ω
    rw [hs, measureReal_def, (measurePreserving_eval (fun _ : Fin R => runLaw a) r).measure_preimage
      MeasurableSet.of_discrete.nullMeasurableSet, runLaw_apply,
      ← ENNReal.ofReal_sum_of_nonneg fun x _ => hnn x, ENNReal.toReal_ofReal
        (Finset.sum_nonneg fun x _ => hnn x)]
    exact hF
  have h := MEDIAN.prob_half_far_le P hR X 0 (1 / 2) (1 / 4) (by norm_num) hX hind hfail
  have he : Real.exp (-2 * R * (1 / 2 - 1 / 4) ^ 2) = Real.exp (-(R : ℝ) / 8) := by
    congr 1
    ring
  rw [he] at h
  refine le_of_eq_of_le ?_ h
  have hS : {ω | R ≤ 2 * (Finset.univ.filter fun i => (1 / 2 : ℝ) < |X i ω - 0|).card} =
      ((Finset.univ.filter fun ω : Fin R → Qubits m =>
        R ≤ 2 * (Finset.univ.filter fun r => F (ω r)).card) : Set (Fin R → Qubits m)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    rw [Finset.filter_congr fun r _ => hfar r ω]
  rw [hS, measureReal_def, ← sum_measure_singleton]
  simp only [P, Measure.pi_singleton, runLaw_apply, Set.mem_singleton_iff]
  rw [ENNReal.toReal_sum fun ω _ => ENNReal.prod_ne_top fun r _ => by simp]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Finset.filter_eq', ite_eq_left (Finset.mem_univ _), Finset.sum_singleton,
    ENNReal.toReal_ofReal (hnn _)]

end

end QCertBench.GAPPEDPE
