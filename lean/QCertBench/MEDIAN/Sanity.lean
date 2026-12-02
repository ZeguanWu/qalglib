import QCertBench.MEDIAN.Statement

/-!
# MEDIAN: sanity checks for the statement

* The hypotheses of `Statement` hold together for every `γ ≥ 0`, `ε ≥ 0`, `μ` and number of runs
  `t`: `t` independent copies of one output law on `ℝ` (repeating one algorithm `t` times) on
  the product space. With the two-point law `mixture`, each run fails with probability exactly
  `γ`, so every `γ ∈ [0, 1/2)` is reached, not only failure probability `0`.
* The success condition is not trivial: `t ≥ 1` values always have a median, so the failure
  event cannot be empty for lack of medians, and a median far from `μ` is a failure.
* The failure form of the conclusion gives the source's success form: every median is within `ε`
  with probability at least `1 − δ`.
* Small examples of `IsMedian`, and the closed-interval form that covers JVV's ratio interval.
-/

namespace QCertBench.MEDIAN

open MeasureTheory ProbabilityTheory

noncomputable section

/-! ### The hypotheses can hold together -/

/-- `t` independent copies of an output law `ν` on `ℝ`: the coordinates of the product space.
They satisfy the hypotheses of `Statement` whenever one run fails with probability at most
`γ`. -/
theorem iid_hyps (t : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (μ ε γ : ℝ)
    (hν : ν.real {x | ε < |x - μ|} ≤ γ) :
    IsProbabilityMeasure (Measure.pi fun _ : Fin t => ν) ∧
      (∀ i : Fin t, Measurable fun ω : Fin t → ℝ => ω i) ∧
      iIndepFun (fun (i : Fin t) (ω : Fin t → ℝ) => ω i) (Measure.pi fun _ => ν) ∧
      ∀ i : Fin t, (Measure.pi fun _ => ν).real {ω : Fin t → ℝ | ε < |ω i - μ|} ≤ γ := by
  refine ⟨inferInstance, fun i => measurable_pi_apply i, ?_, ?_⟩
  · exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  · intro i
    have hs : MeasurableSet {x : ℝ | ε < |x - μ|} :=
      measurableSet_lt measurable_const (by fun_prop)
    have hpre : {ω : Fin t → ℝ | ε < |ω i - μ|} = (Function.eval i) ⁻¹' {x | ε < |x - μ|} := rfl
    rw [hpre, measureReal_def,
      (measurePreserving_eval (fun _ : Fin t => ν) i).measure_preimage hs.nullMeasurableSet]
    rwa [measureReal_def] at hν

/-- The two-point output law: `μ` with probability `1 − γ`, and `μ + 2ε` with probability `γ`. -/
def mixture (γ μ ε : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - γ) • Measure.dirac μ + ENNReal.ofReal γ • Measure.dirac (μ + 2 * ε)

theorem mixture_isProbabilityMeasure {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (μ ε : ℝ) :
    IsProbabilityMeasure (mixture γ μ ε) := by
  constructor
  simp only [mixture, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0]
  simp

/-- Under `mixture`, one run fails with probability exactly `γ` (for `ε > 0`). -/
theorem mixture_fail {γ : ℝ} (h0 : 0 ≤ γ) (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (mixture γ μ ε).real {x | ε < |x - μ|} = γ := by
  have hs : MeasurableSet {x : ℝ | ε < |x - μ|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hμ : μ ∉ {x : ℝ | ε < |x - μ|} := by simp [hε.le]
  have hμ' : μ + 2 * ε ∈ {x : ℝ | ε < |x - μ|} := by
    simp only [Set.mem_ofPred_eq, add_sub_cancel_left]
    rw [abs_of_pos (by linarith)]
    linarith
  rw [measureReal_def]
  simp only [mixture, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs, Set.indicator_of_notMem hμ, Set.indicator_of_mem hμ',
    Pi.one_apply, mul_zero, mul_one, zero_add]
  exact ENNReal.toReal_ofReal h0

/-- The hypotheses of `Statement` hold together for every `0 ≤ γ ≤ 1`, every `μ`, every `ε > 0`
and every number of runs `t`, with each run failing with probability exactly `γ`. -/
theorem hyps_satisfiable {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (t : ℕ) (μ : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin t → Ω → ℝ),
      (∀ i, Measurable (X i)) ∧ iIndepFun X P ∧ ∀ i, P.real {ω | ε < |X i ω - μ|} = γ := by
  have := mixture_isProbabilityMeasure h0 h1 μ ε
  obtain ⟨hP, hX, hind, -⟩ := iid_hyps t (mixture γ μ ε) μ ε γ (mixture_fail h0 μ hε).le
  refine ⟨Fin t → ℝ, inferInstance, Measure.pi fun _ => mixture γ μ ε, hP, fun i ω => ω i, hX,
    hind, fun i => ?_⟩
  have hs : MeasurableSet {x : ℝ | ε < |x - μ|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hpre : {ω : Fin t → ℝ | ε < |ω i - μ|} = (Function.eval i) ⁻¹' {x | ε < |x - μ|} := rfl
  rw [hpre, measureReal_def,
    (measurePreserving_eval (fun _ : Fin t => mixture γ μ ε) i).measure_preimage
      hs.nullMeasurableSet, ← measureReal_def]
  exact mixture_fail h0 μ hε

/-- An estimator that always outputs `μ` never fails, for any `ε ≥ 0`. -/
theorem dirac_fail (μ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.dirac μ).real {x | ε < |x - μ|} = 0 := by
  have hs : MeasurableSet {x : ℝ | ε < |x - μ|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hμ : μ ∉ {x : ℝ | ε < |x - μ|} := by simp [hε]
  rw [measureReal_def, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hμ]
  simp

/-- The hypotheses of `Statement` also hold together at the edge `ε = 0` (exact estimates), for
every `γ ≥ 0`, `μ` and `t`. -/
theorem hyps_satisfiable_of_nonneg {γ : ℝ} (h0 : 0 ≤ γ) (t : ℕ) (μ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin t → Ω → ℝ),
      (∀ i, Measurable (X i)) ∧ iIndepFun X P ∧ ∀ i, P.real {ω | ε < |X i ω - μ|} ≤ γ := by
  obtain ⟨hP, hX, hind, hfail⟩ :=
    iid_hyps t (Measure.dirac μ) μ ε γ (by rw [dirac_fail μ hε]; exact h0)
  exact ⟨Fin t → ℝ, inferInstance, Measure.pi fun _ => Measure.dirac μ, hP, fun i ω => ω i, hX,
    hind, hfail⟩

/-! ### The success condition is not trivial -/

/-- Every nonempty list of values has a median. -/
theorem exists_isMedian {t : ℕ} (ht : 0 < t) (x : Fin t → ℝ) : ∃ m, IsMedian x m := by
  classical
  let S : Finset ℝ := (Finset.univ.image x).filter fun m =>
    t ≤ 2 * (Finset.univ.filter fun i => x i ≤ m).card
  have hS : S.Nonempty := by
    obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ x ⟨⟨0, ht⟩, Finset.mem_univ _⟩
    refine ⟨x i0, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨⟨i0, rfl⟩, ?_⟩
    have : (Finset.univ.filter fun i => x i ≤ x i0) = Finset.univ := by
      ext i; simp [hi0 i (Finset.mem_univ _)]
    rw [this, Finset.card_univ, Fintype.card_fin]; omega
  refine ⟨S.min' hS, (Finset.mem_filter.1 (S.min'_mem hS)).2, ?_⟩
  by_contra h
  push Not at h
  set m := S.min' hS with hm
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin t))) (fun i => m ≤ x i)
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hsplit
  have hne : (Finset.univ.filter fun i => x i < m).Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image _ x hne
  have hk' : x k < m := (Finset.mem_filter.1 hk).2
  have hkS : x k ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨⟨k, rfl⟩, ?_⟩
    have hsub : (Finset.univ.filter fun i => x i < m) ⊆
        (Finset.univ.filter fun i => x i ≤ x k) := by
      intro i hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hkmax i hi⟩
    have := Finset.card_le_card hsub
    omega
  have := S.min'_le (x k) hkS
  linarith

/-- A median far from `μ` is a failure: one run with output `μ + 2ε` fails the success condition
(the failure event is not empty). -/
example (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, IsMedian (fun _ : Fin 1 => μ + 2 * ε) m ∧ ε < |m - μ| := by
  refine ⟨μ + 2 * ε, ?_, ?_⟩
  · simp [IsMedian]
  · rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith

/-- The failure form of the conclusion gives the source's success form: every median is within
`ε` with probability at least `1 − δ`. -/
theorem success_of_failure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {t : ℕ} (X : Fin t → Ω → ℝ) (μ ε δ : ℝ)
    (h : P.real {ω | ∃ m, IsMedian (fun i => X i ω) m ∧ ε < |m - μ|} ≤ δ) :
    1 - δ ≤ P.real {ω | ∀ m, IsMedian (fun i => X i ω) m → |m - μ| ≤ ε} := by
  have hc : {ω | ∀ m, IsMedian (fun i => X i ω) m → |m - μ| ≤ ε} =
      {ω | ∃ m, IsMedian (fun i => X i ω) m ∧ ε < |m - μ|}ᶜ := by
    ext ω; simp [not_lt]
  have hu := measureReal_union_le (μ := P) {ω | ∃ m, IsMedian (fun i => X i ω) m ∧ ε < |m - μ|}
    {ω | ∃ m, IsMedian (fun i => X i ω) m ∧ ε < |m - μ|}ᶜ
  rw [Set.union_compl_self, probReal_univ] at hu
  rw [hc]
  linarith

/-! ### Examples of `IsMedian`, and intervals -/

example : IsMedian ![1, 2, 3] 2 := by
  simp only [IsMedian, Finset.card_filter, Fin.sum_univ_three]; norm_num

example : ¬ IsMedian ![1, 2, 3] 3 := by
  simp only [IsMedian, Finset.card_filter, Fin.sum_univ_three]; norm_num

/-- For an even number of values, every point between the two middle values is a median. -/
example : IsMedian ![1, 2] 1 ∧ IsMedian ![1, 2] (3 / 2) ∧ IsMedian ![1, 2] 2 := by
  simp only [IsMedian, Finset.card_filter, Fin.sum_univ_two]; norm_num

/-- A closed interval `[a, b]` is the additive window with center `(a+b)/2` and radius `(b−a)/2`,
so `Statement` also covers JVV's ratio window `[f/(1+ε), (1+ε)f]`. -/
theorem abs_sub_mid_le_iff (a b x : ℝ) :
    |x - (a + b) / 2| ≤ (b - a) / 2 ↔ a ≤ x ∧ x ≤ b := by
  rw [abs_le]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end

end QCertBench.MEDIAN
