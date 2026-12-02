import QCertBench.MEANBOUNDED.T5Parts

/-!
# MEANBOUNDED: Theorem 5's success probability

* `part_fail`: after a good sample, the median of the `R′` executions of Algorithm 2 on a part misses the
  part's mean by more than `ε/(8σ)` with probability at most `1/9` (Lemma 4 per execution, item
  MEDIAN's Lemma 1 at `γ = 1/5`: the remark after Lemma 4, issue MEAN-2).
* `var_fail`: Algorithm 3 misses `𝔼[v]` by more than `ε` with probability at most `1/3` (Chebyshev for
  the sample, conditioning on the sample, the union bound).
-/

namespace QCertBench.MEANBOUNDED

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS Matrix MeasureTheory ProbabilityTheory

noncomputable section

/-- The hypothesis of `median_core`, Theorem 3's accuracy for any number of runs. -/
def CoreHyp (C₀ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ R : ℕ, C₀ * Real.log (1 / δ) ≤ R →
    ∀ (a g b c : ℕ) (dec : Qubits b → ℝ) (t : ℕ), 1 ≤ t →
    ∀ (P : Op (a + g)) (p : Qubits a → ℝ) (Y : Op (a + (b + c))) (code : Qubits a → Qubits b),
      IsSynthesizer a g P p → IsValueOracle a b c Y code →
      (∀ ℓ, 0 ≤ value dec code ℓ ∧ value dec code ℓ ≤ 1) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (X : Fin R → Ω → Qubits (aeBits t)),
        (∀ i, Measurable (X i)) → iIndepFun X Pr →
        (∀ i y, Pr.real {ω | X i ω = y} = runProb a g b c dec (aeBits t) P Y y) →
        Pr.real {ω | ∃ med, MEDIAN.IsMedian (fun i => runEst (aeBits t) (X i ω)) med ∧
          Real.pi ^ 2 * (Real.sqrt (mean p (value dec code)) / t + 1 / (t : ℝ) ^ 2) <
            |med - mean p (value dec code)|} ≤ δ

/-- MEDIAN's Lemma 1 at `γ = 1/5`. -/
def MedHyp (Cm : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ t : ℕ, Cm * Real.log (1 / δ) ≤ t →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Fin t → Ω → ℝ) (μ ε : ℝ),
      (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i, P.real {ω | ε < |X i ω - μ|} ≤ 1 / 5) →
      P.real {ω | ∃ m, MEDIAN.IsMedian (fun i => X i ω) m ∧ ε < |m - μ|} ≤ δ

lemma eps'_bounds {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hε4 : ε < 4 * σ) :
    0 < ε / (32 * σ) ∧ ε / (32 * σ) < 1 / 2 := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- **The boosted Algorithm 2 on a part, after a good sample.** -/
theorem part_fail {C₀ Cm : ℝ} (hcore : CoreHyp C₀) (hmed : MedHyp Cm) {R' : ℕ}
    (hR' : Cm * Real.log (1 / (1 / 9)) ≤ R') {a g b c : ℕ} {dec : Qubits b → ℝ} {σ ε : ℝ}
    (hσ : 0 < σ) (hε : 0 < ε) (hε4 : ε < 4 * σ) {P : Op (a + g)} {p : Qubits a → ℝ}
    {Y : Op (a + (b + c))} {code : Qubits a → Qubits b} (hP : IsSynthesizer a g P p)
    (hY : IsValueOracle a b c Y code) (hvar : var p (value dec code) ≤ σ ^ 2)
    {Ω : Type} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {E : Qubits b × Bool × Fin R' → Ω → (j : Fin (l2k (ε / (32 * σ)) + 1)) →
      Fin (l2Runs C₀ (ε / (32 * σ)) j) → Qubits (aeBits (l2t dconst (ε / (32 * σ))))}
    (hEm : ∀ e, Measurable (E e)) (hEi : iIndepFun E Pr)
    (hEw : ∀ e j, iIndepFun (fun i ω => E e ω j i) Pr)
    (hEl : ∀ y₀ s r j i y, Pr.real {ω | E (y₀, s, r) ω j i = y} =
      runProb a g b c (l2Dec (varDec dec σ y₀ s) j) (aeBits (l2t dconst (ε / (32 * σ)))) P Y y)
    {y₀ : Qubits b} (hgood : |dec y₀ / σ - mean p (value dec code) / σ| ≤ 3) (s : Bool) :
    Pr.real {ω | ε / (8 * σ) < |medOf (fun r => l2Est (E (y₀, s, r) ω)) -
      mean p (value (varDec dec σ y₀ s) code)|} ≤ 1 / 9 := by
  obtain ⟨hε'0, hε'2⟩ := eps'_bounds hσ hε hε4
  obtain ⟨garb, hPg⟩ := hP
  set Es := mean p (value (varDec dec σ y₀ s) code) with hEs
  set Ss := secondMoment p (value (varDec dec σ y₀ s) code) with hSs
  have hS1 : Ss ≤ 1 := secondMoment_part_le hPg.2.1 hPg.2.2.1 hσ hvar rfl hgood s
  have hS0 : 0 ≤ Ss := Finset.sum_nonneg fun ℓ _ => mul_nonneg (hPg.2.1 ℓ) (sq_nonneg _)
  set thr := ε / (32 * σ) * (Real.sqrt Ss + 1) ^ 2 with hthr
  have hthr_le : thr ≤ ε / (8 * σ) := by
    have h1 : Real.sqrt Ss ≤ 1 := Real.sqrt_le_one.mpr hS1
    have h2 : (Real.sqrt Ss + 1) ^ 2 ≤ 4 := by nlinarith [Real.sqrt_nonneg Ss]
    calc thr ≤ ε / (32 * σ) * 4 := mul_le_mul_of_nonneg_left h2 hε'0.le
      _ = ε / (8 * σ) := by field_simp; ring
  -- one execution of Algorithm 2 fails with probability at most 1/5
  have hexec : ∀ r : Fin R', Pr.real {ω | thr < |l2Est (E (y₀, s, r) ω) - Es|} ≤ 1 / 5 := by
    intro r
    have hl2 := l2_fail hcore a g b c (varDec dec σ y₀ s) hε'0 hε'2 P p Y code ⟨garb, hPg⟩ hY
      (fun ℓ => varDec_nonneg dec σ y₀ s (code ℓ)) Ω Pr (fun j i ω => E (y₀, s, r) ω j i)
      (fun j i => (measurable_pi_apply i).comp ((measurable_pi_apply j).comp (hEm _)))
      (fun j => hEw _ j) (fun j i y => hEl y₀ s r j i y)
    refine le_trans (measureReal_mono fun ω hω => ?_) hl2
    exact ⟨fun j => medOf fun i => runEst (aeBits (l2t dconst (ε / (32 * σ)))) (E (y₀, s, r) ω j i),
      fun j => medOf_isMedian _, hω⟩
  -- the median of the executions
  have hinj : Function.Injective fun r : Fin R' => (y₀, s, r) := fun r r' h => by
    simpa using h
  have hl2m : Measurable (fun e : ((j : Fin (l2k (ε / (32 * σ)) + 1)) →
      Fin (l2Runs C₀ (ε / (32 * σ)) j) → Qubits (aeBits (l2t dconst (ε / (32 * σ))))) => l2Est e) :=
    measurable_of_countable _
  have hXi : iIndepFun (fun r ω => l2Est (E (y₀, s, r) ω)) Pr :=
    (hEi.precomp hinj).comp (fun _ e => l2Est e) fun _ => hl2m
  have hXm : ∀ r : Fin R', Measurable fun ω => l2Est (E (y₀, s, r) ω) :=
    fun r => hl2m.comp (hEm _)
  have hm := hmed (1 / 9) (by norm_num) R' hR' Ω Pr (fun r ω => l2Est (E (y₀, s, r) ω)) Es thr hXm hXi
    hexec
  refine le_trans (measureReal_mono fun ω hω => ?_) hm
  exact ⟨_, medOf_isMedian _, lt_of_le_of_lt hthr_le hω⟩

/-- **Theorem 5's failure probability** is at most `1/3`. -/
theorem var_fail {C₀ Cm : ℝ} (hcore : CoreHyp C₀) (hmed : MedHyp Cm) {R' : ℕ}
    (hR' : Cm * Real.log (1 / (1 / 9)) ≤ R') {a g b c : ℕ} {dec : Qubits b → ℝ} {σ ε : ℝ}
    (hσ : 0 < σ) (hε : 0 < ε) (hε4 : ε < 4 * σ) {P : Op (a + g)} {p : Qubits a → ℝ}
    {Y : Op (a + (b + c))} {code : Qubits a → Qubits b} (hP : IsSynthesizer a g P p)
    (hY : IsValueOracle a b c Y code) (hvar : var p (value dec code) ≤ σ ^ 2)
    {Ω : Type} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {V : Ω → Qubits b}
    {E : Qubits b × Bool × Fin R' → Ω → (j : Fin (l2k (ε / (32 * σ)) + 1)) →
      Fin (l2Runs C₀ (ε / (32 * σ)) j) → Qubits (aeBits (l2t dconst (ε / (32 * σ))))}
    (hVm : Measurable V) (hEm : ∀ e, Measurable (E e)) (hVE : IndepFun V (fun ω e => E e ω) Pr)
    (hEi : iIndepFun E Pr) (hEw : ∀ e j, iIndepFun (fun i ω => E e ω j i) Pr)
    (hVl : ∀ v, Pr.real {ω | V ω = v} = sampleProb a g b c P Y v)
    (hEl : ∀ y₀ s r j i y, Pr.real {ω | E (y₀, s, r) ω j i = y} =
      runProb a g b c (l2Dec (varDec dec σ y₀ s) j) (aeBits (l2t dconst (ε / (32 * σ)))) P Y y) :
    Pr.real {ω | ε < |varEst dec σ (V ω) (fun sr => E (V ω, sr) ω) - mean p (value dec code)|} ≤
      1 / 3 := by
  obtain ⟨garb, hPg⟩ := id hP
  set μ := mean p (value dec code) with hμ
  set bad : Qubits b → Prop := fun y₀ => 3 < |dec y₀ / σ - μ / σ| with hbad
  set F : Qubits b → Bool → Set (Qubits b × Bool × Fin R' → (j : Fin (l2k (ε / (32 * σ)) + 1)) →
      Fin (l2Runs C₀ (ε / (32 * σ)) j) → Qubits (aeBits (l2t dconst (ε / (32 * σ))))) :=
    fun y₀ s => {e | ε / (8 * σ) < |medOf (fun r => l2Est (e (y₀, s, r))) -
      mean p (value (varDec dec σ y₀ s) code)|} with hF
  set W : Ω → (Qubits b × Bool × Fin R' → (j : Fin (l2k (ε / (32 * σ)) + 1)) →
      Fin (l2Runs C₀ (ε / (32 * σ)) j) → Qubits (aeBits (l2t dconst (ε / (32 * σ))))) :=
    fun ω e => E e ω with hW
  have hWm : Measurable W := measurable_pi_iff.mpr hEm
  -- the failure event is in the bad sample or a failed part
  have hsub : {ω | ε < |varEst dec σ (V ω) (fun sr => E (V ω, sr) ω) - μ|} ⊆
      V ⁻¹' {y | bad y} ∪ ⋃ s : Bool, ⋃ y₀ ∈ Finset.univ.filter (fun y => ¬ bad y),
        V ⁻¹' {y₀} ∩ W ⁻¹' F y₀ s := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_singleton_iff, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists,
      not_and] at hn
    obtain ⟨hgood, hparts⟩ := hn
    have hpart : ∀ s : Bool, |medOf (fun r => l2Est (E (V ω, s, r) ω)) -
        mean p (value (varDec dec σ (V ω) s) code)| ≤ ε / (8 * σ) := by
      intro s
      have := hparts s (V ω) hgood rfl
      simp only [hF, hW, Set.mem_ofPred_eq, not_lt] at this
      exact this
    have := varEst_close hPg.2.2.1 hσ dec code (V ω) _ _ (hpart false) (hpart true)
    exact absurd hω (not_lt.2 this)
  -- the bad sample (Chebyshev)
  have hfin : ∀ (S : Set (Qubits b)), MeasurableSet S := fun S => (Set.toFinite S).measurableSet
  have hbadP : Pr.real (V ⁻¹' {y | bad y}) ≤ 1 / 9 := by
    have hset : V ⁻¹' {y | bad y} = V ⁻¹' ↑(Finset.univ.filter fun y => bad y) := by
      ext ω
      simp
    rw [hset, ← sum_measureReal_preimage_singleton _ (fun y _ => hVm (hfin _))]
    simp only [Set.preimage, Set.mem_singleton_iff]
    simp_rw [hVl, sampleProb_eq hP hY]
    rw [Finset.sum_comm]
    calc ∑ ℓ, ∑ y ∈ Finset.univ.filter (fun y => bad y), (if code ℓ = y then p ℓ else 0)
        = ∑ ℓ, (if 3 < |value dec code ℓ / σ - μ / σ| then p ℓ else 0) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Finset.sum_ite_eq]
          by_cases h : bad (code ℓ)
          · have hm : code ℓ ∈ Finset.univ.filter (fun y => bad y) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
            rw [ite_eq_left hm]
            exact (ite_eq_left h).symm
          · have hm : code ℓ ∉ Finset.univ.filter (fun y => bad y) :=
              fun hm => h (Finset.mem_filter.1 hm).2
            rw [ite_eq_right hm]
            exact (ite_eq_right h).symm
      _ ≤ 1 / 9 := chebyshev hPg.2.1 hσ hvar
  -- a failed part after a good sample
  have hpartP : ∀ s : Bool, Pr.real (⋃ y₀ ∈ Finset.univ.filter (fun y => ¬ bad y),
      V ⁻¹' {y₀} ∩ W ⁻¹' F y₀ s) ≤ 1 / 9 := by
    intro s
    have hW_F : ∀ y₀, ¬ bad y₀ → Pr.real (W ⁻¹' F y₀ s) ≤ 1 / 9 := by
      intro y₀ hg
      have hg' : |dec y₀ / σ - μ / σ| ≤ 3 := not_lt.1 hg
      exact part_fail hcore hmed hR' hσ hε hε4 hP hY hvar hEm hEi hEw hEl hg' s
    calc Pr.real (⋃ y₀ ∈ Finset.univ.filter (fun y => ¬ bad y), V ⁻¹' {y₀} ∩ W ⁻¹' F y₀ s)
        ≤ ∑ y₀ ∈ Finset.univ.filter (fun y => ¬ bad y), Pr.real (V ⁻¹' {y₀} ∩ W ⁻¹' F y₀ s) :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ y₀ ∈ Finset.univ.filter (fun y => ¬ bad y), Pr.real (V ⁻¹' {y₀}) * Pr.real (W ⁻¹' F y₀ s) := by
          refine Finset.sum_congr rfl fun y₀ _ => ?_
          rw [measureReal_def, measureReal_def, measureReal_def,
            hVE.measure_inter_preimage_eq_mul _ _ (hfin _) ((Set.toFinite _).measurableSet),
            ENNReal.toReal_mul]
      _ ≤ ∑ y₀ ∈ Finset.univ.filter (fun y => ¬ bad y), Pr.real (V ⁻¹' {y₀}) * (1 / 9) := by
          refine Finset.sum_le_sum fun y₀ hy => ?_
          exact mul_le_mul_of_nonneg_left (hW_F y₀ (Finset.mem_filter.1 hy).2) measureReal_nonneg
      _ ≤ ∑ y₀, Pr.real (V ⁻¹' {y₀}) * (1 / 9) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => mul_nonneg measureReal_nonneg (by norm_num)
      _ = 1 / 9 := by
          rw [← Finset.sum_mul, sum_measureReal_preimage_singleton _ (fun y _ => hVm (hfin _))]
          simp
  calc Pr.real {ω | ε < |varEst dec σ (V ω) (fun sr => E (V ω, sr) ω) - μ|}
      ≤ Pr.real (V ⁻¹' {y | bad y} ∪ ⋃ s : Bool, ⋃ y₀ ∈ Finset.univ.filter (fun y => ¬ bad y),
          V ⁻¹' {y₀} ∩ W ⁻¹' F y₀ s) := measureReal_mono hsub
    _ ≤ Pr.real (V ⁻¹' {y | bad y}) + Pr.real (⋃ s : Bool, ⋃ y₀ ∈ Finset.univ.filter
          (fun y => ¬ bad y), V ⁻¹' {y₀} ∩ W ⁻¹' F y₀ s) := measureReal_union_le _ _
    _ ≤ 1 / 9 + ∑ s : Bool, Pr.real (⋃ y₀ ∈ Finset.univ.filter (fun y => ¬ bad y),
          V ⁻¹' {y₀} ∩ W ⁻¹' F y₀ s) := by
        gcongr
        exact measureReal_iUnion_fintype_le _
    _ ≤ 1 / 9 + (1 / 9 + 1 / 9) := by
        gcongr
        rw [Fintype.sum_bool]
        exact add_le_add (hpartP true) (hpartP false)
    _ = 1 / 3 := by norm_num

end

end QCertBench.MEANBOUNDED
