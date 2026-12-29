import QAlgLib.MATCONC.Rademacher

/-!
# LIUQDRIFT, part 2: probabilities of events of random signs (for Eq. (12))

Tools for the proof of Eq. (12) of `Liu26` (arXiv:2610.18589v1, App. B1, p. 15). An event that depends
only on finitely many independent Rademacher signs has the probability of a uniformly random sign
pattern: `Pr(Q(γ)) = 2^{−L} #{p : Q(pm ∘ p)}` (`prob_eq_card`, from item MATCONC's `prob_pattern`).
With this,

* `prob_eq_avg` is the conditioning that the proof of (12) uses twice ("condition on `σ`", and the
  second application of Fact 2 "for any such `τ'`"): when `σ` and `τ` are two parts of one Rademacher
  family, `Pr(Q(σ, τ))` is the average over the values `s` of `σ` of `Pr(Q(s, τ))`;
* `identDistrib_vec` and `indepFun_vec` give the hypotheses of Fact 3 (item MATCONC3's `decoupling`)
  for `τ` and the copy `τ' = σ`.

These are routine local steps; none is a claim of the source.
-/

namespace QAlgLib.LIUQDRIFT

open MeasureTheory ProbabilityTheory
open QAlgLib.MATCONC (pm IsRademacherFamily)

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma pm_injective : Function.Injective pm := by
  intro a b h
  cases a <;> cases b
  · rfl
  · norm_num [pm] at h
  · norm_num [pm] at h
  · rfl

lemma pm_sq_eq_one (b : Bool) : pm b ^ 2 = 1 := by
  cases b <;> norm_num [pm]

section Pattern

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {γ : κ → Ω → ℝ}

omit [IsProbabilityMeasure μ] [DecidableEq κ] in
lemma measurableSet_pattern (h : IsRademacherFamily μ γ) (p : κ → Bool) :
    MeasurableSet {ω | ∀ ℓ, γ ℓ ω = pm (p ℓ)} := by
  have e : {ω | ∀ ℓ, γ ℓ ω = pm (p ℓ)} = ⋂ ℓ, γ ℓ ⁻¹' {pm (p ℓ)} := by
    ext ω
    simp
  rw [e]
  exact MeasurableSet.iInter fun ℓ => h.measurable ℓ (measurableSet_singleton _)

open Classical in
/-- **The probability of an event of the signs is a count of sign patterns**: for a Rademacher
family `γ` and any property `Q` of the vector of signs, `Pr(Q(γ)) = 2^{−L} #{p : Q(pm ∘ p)}`. -/
lemma prob_eq_card (h : IsRademacherFamily μ γ) (Q : (κ → ℝ) → Prop) :
    μ.real {ω | Q fun ℓ => γ ℓ ω} = (Fintype.card (κ → Bool) : ℝ)⁻¹ *
      (Finset.univ.filter fun p : κ → Bool => Q fun ℓ => pm (p ℓ)).card := by
  classical
  set good := Finset.univ.filter fun p : κ → Bool => Q fun ℓ => pm (p ℓ) with hgood
  set E : (κ → Bool) → Set Ω := fun p => {ω | ∀ ℓ, γ ℓ ω = pm (p ℓ)} with hE
  have hnull : μ.real {ω | ¬∀ ℓ, γ ℓ ω = 1 ∨ γ ℓ ω = -1} = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.1 (ae_all_iff.2 h.ae_sign)
  have hdisj : Set.PairwiseDisjoint (↑good : Set (κ → Bool)) E := by
    intro p _ q _ hpq
    refine Set.disjoint_left.2 fun ω hp hq => hpq (funext fun ℓ => pm_injective ?_)
    have h1 : γ ℓ ω = pm (p ℓ) := hp ℓ
    have h2 : γ ℓ ω = pm (q ℓ) := hq ℓ
    rw [← h1, ← h2]
  have hunion : μ.real (⋃ p ∈ good, E p) = (Fintype.card (κ → Bool) : ℝ)⁻¹ * good.card := by
    rw [measureReal_biUnion_finset hdisj fun p _ => measurableSet_pattern h p]
    rw [Finset.sum_congr rfl fun p _ => h.prob_pattern p, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsub1 : (⋃ p ∈ good, E p) ⊆ {ω | Q fun ℓ => γ ℓ ω} := by
    intro ω hω
    simp only [Set.mem_iUnion] at hω
    obtain ⟨p, hp, hωp⟩ := hω
    have e : (fun ℓ => γ ℓ ω) = fun ℓ => pm (p ℓ) := funext hωp
    change Q fun ℓ => γ ℓ ω
    rw [e]
    exact (Finset.mem_filter.1 hp).2
  have hsub2 : {ω | Q fun ℓ => γ ℓ ω} ⊆
      {ω | ¬∀ ℓ, γ ℓ ω = 1 ∨ γ ℓ ω = -1} ∪ ⋃ p ∈ good, E p := by
    intro ω hω
    by_cases hs : ∀ ℓ, γ ℓ ω = 1 ∨ γ ℓ ω = -1
    · refine Or.inr ?_
      have hσ : ∀ ℓ, γ ℓ ω = pm (decide (γ ℓ ω = 1)) := by
        intro ℓ
        rcases hs ℓ with e | e
        · simp [pm, e]
        · rw [e]
          norm_num [pm]
      have hmem : (fun ℓ => decide (γ ℓ ω = 1)) ∈ good := by
        rw [hgood, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have e : (fun ℓ => pm (decide (γ ℓ ω = 1))) = fun ℓ => γ ℓ ω :=
          funext fun ℓ => (hσ ℓ).symm
        rw [e]
        exact hω
      exact Set.mem_biUnion (Finset.mem_coe.2 hmem) hσ
    · exact Or.inl hs
  refine le_antisymm ?_ ?_
  · calc μ.real {ω | Q fun ℓ => γ ℓ ω}
        ≤ μ.real ({ω | ¬∀ ℓ, γ ℓ ω = 1 ∨ γ ℓ ω = -1} ∪ ⋃ p ∈ good, E p) := measureReal_mono hsub2
      _ ≤ μ.real {ω | ¬∀ ℓ, γ ℓ ω = 1 ∨ γ ℓ ω = -1} + μ.real (⋃ p ∈ good, E p) :=
          measureReal_union_le _ _
      _ = (Fintype.card (κ → Bool) : ℝ)⁻¹ * good.card := by rw [hnull, zero_add, hunion]
  · rw [← hunion]
    exact measureReal_mono hsub1

/-- An event and its complement: `Pr(Q(γ)) = 1 − Pr(¬Q(γ))`, with no measurability condition. -/
lemma prob_eq_one_sub (h : IsRademacherFamily μ γ) (Q : (κ → ℝ) → Prop) :
    μ.real {ω | Q fun ℓ => γ ℓ ω} = 1 - μ.real {ω | ¬Q fun ℓ => γ ℓ ω} := by
  classical
  rw [prob_eq_card h Q, prob_eq_card h fun x => ¬Q x]
  have hpos : (0 : ℝ) < Fintype.card (κ → Bool) := by exact_mod_cast Fintype.card_pos
  have key : ∀ a b : ℕ, a + b = Fintype.card (κ → Bool) →
      (Fintype.card (κ → Bool) : ℝ)⁻¹ * a = 1 - (Fintype.card (κ → Bool) : ℝ)⁻¹ * b := by
    intro a b hab
    have e : (a : ℝ) = Fintype.card (κ → Bool) - b := by
      rw [← hab]
      push_cast
      ring
    rw [e, mul_sub, inv_mul_cancel₀ hpos.ne']
  apply key
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (κ → Bool)))
    (fun p => Q fun ℓ => pm (p ℓ))
  rw [Finset.card_univ] at hc
  convert hc

/-- **Monotonicity over the sign patterns**: if `Q₁` implies `Q₂` at every sign vector, then
`Pr(Q₁(γ)) ≤ Pr(Q₂(γ))`. -/
lemma prob_mono_signs (h : IsRademacherFamily μ γ) {Q₁ Q₂ : (κ → ℝ) → Prop}
    (hQ : ∀ p : κ → Bool, Q₁ (fun ℓ => pm (p ℓ)) → Q₂ fun ℓ => pm (p ℓ)) :
    μ.real {ω | Q₁ fun ℓ => γ ℓ ω} ≤ μ.real {ω | Q₂ fun ℓ => γ ℓ ω} := by
  classical
  rw [prob_eq_card h Q₁, prob_eq_card h Q₂]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun p hp =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ p (Finset.mem_filter.1 hp).2⟩

end Pattern

/-! ## Two parts of one Rademacher family -/

section Pair

variable {κ₁ κ₂ : Type*} {σ : κ₁ → Ω → ℝ} {τ : κ₂ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
lemma rademacher_inl (h : IsRademacherFamily μ (Sum.elim σ τ)) : IsRademacherFamily μ σ :=
  ⟨fun y => h.measurable (Sum.inl y), by have h' := h.indep.precomp Sum.inl_injective; exact h',
    fun y => h.prob_one (Sum.inl y), fun y => h.prob_neg_one (Sum.inl y)⟩

omit [IsProbabilityMeasure μ] in
lemma rademacher_inr (h : IsRademacherFamily μ (Sum.elim σ τ)) : IsRademacherFamily μ τ :=
  ⟨fun y => h.measurable (Sum.inr y), by have h' := h.indep.precomp Sum.inr_injective; exact h',
    fun y => h.prob_one (Sum.inr y), fun y => h.prob_neg_one (Sum.inr y)⟩

variable [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- **Conditioning on `σ`**: if `σ` and `τ` are the two parts of one Rademacher family, then
`Pr(Q(σ, τ))` is the average, over the `2^{|κ₁|}` sign vectors `s`, of `Pr(Q(s, τ))`. -/
lemma prob_eq_avg (h : IsRademacherFamily μ (Sum.elim σ τ)) (Q : (κ₁ → ℝ) → (κ₂ → ℝ) → Prop) :
    μ.real {ω | Q (fun y => σ y ω) fun z => τ z ω} = (Fintype.card (κ₁ → Bool) : ℝ)⁻¹ *
      ∑ p : κ₁ → Bool, μ.real {ω | Q (fun y => pm (p y)) fun z => τ z ω} := by
  classical
  have h1 : μ.real {ω | Q (fun y => σ y ω) fun z => τ z ω} =
      (Fintype.card (κ₁ ⊕ κ₂ → Bool) : ℝ)⁻¹ *
        ∑ x : κ₁ ⊕ κ₂ → Bool,
          (if Q (fun y => pm (x (Sum.inl y))) (fun z => pm (x (Sum.inr z))) then (1 : ℝ) else 0) := by
    have e := prob_eq_card h fun x => Q (fun y => x (Sum.inl y)) fun z => x (Sum.inr z)
    rw [Finset.card_filter] at e
    push_cast at e
    exact e
  have h2 : ∀ p : κ₁ → Bool, μ.real {ω | Q (fun y => pm (p y)) fun z => τ z ω} =
      (Fintype.card (κ₂ → Bool) : ℝ)⁻¹ *
        ∑ q : κ₂ → Bool, (if Q (fun y => pm (p y)) (fun z => pm (q z)) then (1 : ℝ) else 0) := by
    intro p
    have e := prob_eq_card (rademacher_inr h) fun x => Q (fun y => pm (p y)) x
    rw [Finset.card_filter] at e
    push_cast at e
    exact e
  have hsum : ∑ x : κ₁ ⊕ κ₂ → Bool,
        (if Q (fun y => pm (x (Sum.inl y))) (fun z => pm (x (Sum.inr z))) then (1 : ℝ) else 0) =
      ∑ p : κ₁ → Bool, ∑ q : κ₂ → Bool,
        (if Q (fun y => pm (p y)) (fun z => pm (q z)) then (1 : ℝ) else 0) :=
    calc _ = ∑ pq : (κ₁ → Bool) × (κ₂ → Bool),
          (if Q (fun y => pm (pq.1 y)) (fun z => pm (pq.2 z)) then (1 : ℝ) else 0) :=
          ((Equiv.sumArrowEquivProdArrow κ₁ κ₂ Bool).symm.sum_comp _).symm
      _ = _ := Fintype.sum_prod_type' fun (p : κ₁ → Bool) (q : κ₂ → Bool) =>
          (if Q (fun y => pm (p y)) (fun z => pm (q z)) then (1 : ℝ) else 0)
  have hcard : (Fintype.card (κ₁ ⊕ κ₂ → Bool) : ℝ) =
      (Fintype.card (κ₁ → Bool) : ℝ) * Fintype.card (κ₂ → Bool) := by
    simp [Fintype.card_sum, pow_add]
  rw [h1, hsum, hcard, Finset.sum_congr rfl fun p _ => h2 p, ← Finset.mul_sum, mul_inv, mul_assoc]

/-- The conditioning in the form the proof of (12) uses it: if `Pr(Q(s, τ)) ≤ ε` for every sign vector
`s` with the property `G`, then `Pr(Q(σ, τ)) ≤ ε + Pr(¬G(σ))`. -/
lemma prob_le_of_forall (h : IsRademacherFamily μ (Sum.elim σ τ)) (Q : (κ₁ → ℝ) → (κ₂ → ℝ) → Prop)
    (G : (κ₁ → ℝ) → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (hG : ∀ p : κ₁ → Bool, G (fun y => pm (p y)) →
      μ.real {ω | Q (fun y => pm (p y)) fun z => τ z ω} ≤ ε) :
    μ.real {ω | Q (fun y => σ y ω) fun z => τ z ω} ≤ ε + μ.real {ω | ¬G fun y => σ y ω} := by
  classical
  have hgood := prob_eq_card (rademacher_inl h) G
  have hcomp := prob_eq_one_sub (rademacher_inl h) G
  have hboole : ∑ p : κ₁ → Bool, (if G (fun y => pm (p y)) then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun p : κ₁ → Bool => G fun y => pm (p y)).card : ℝ) := by
    rw [Finset.sum_boole]
  have hle : ∀ p : κ₁ → Bool, μ.real {ω | Q (fun y => pm (p y)) fun z => τ z ω} ≤
      1 - (1 - ε) * (if G (fun y => pm (p y)) then (1 : ℝ) else 0) := by
    intro p
    split_ifs with hp
    · linarith [hG p hp]
    · have := measureReal_le_one (μ := μ) (s := {ω | Q (fun y => pm (p y)) fun z => τ z ω})
      linarith
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hle p
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hboole, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hsum
  have hpos : (0 : ℝ) < Fintype.card (κ₁ → Bool) := by exact_mod_cast Fintype.card_pos
  have hgc : ((Finset.univ.filter fun p : κ₁ → Bool => G fun y => pm (p y)).card : ℝ) ≤
      Fintype.card (κ₁ → Bool) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_univ.le
  rw [prob_eq_avg h Q]
  generalize ∑ p : κ₁ → Bool, μ.real {ω | Q (fun y => pm (p y)) fun z => τ z ω} = S at hsum ⊢
  generalize ((Finset.univ.filter fun p : κ₁ → Bool => G fun y => pm (p y)).card : ℝ) = g
    at hsum hgood hgc
  generalize (Fintype.card (κ₁ → Bool) : ℝ) = c at hsum hgood hgc hpos ⊢
  have h3 : c⁻¹ * g ≤ 1 := by
    rw [inv_mul_le_iff₀ hpos]
    linarith
  have h4 : ε * (c⁻¹ * g) ≤ ε := mul_le_of_le_one_right hε h3
  have h5 : c⁻¹ * S ≤ c⁻¹ * (c - (1 - ε) * g) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hpos.le)
  have h6 : c⁻¹ * (c - (1 - ε) * g) = 1 - c⁻¹ * g + ε * (c⁻¹ * g) := by
    rw [mul_sub, inv_mul_cancel₀ hpos.ne']
    ring
  linarith

end Pair

/-! ## The hypotheses of Fact 3 for `τ` and the copy `τ' = σ` -/

section Copy

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {σ τ : κ → Ω → ℝ}

/-- `σ` and `τ` have the same law: both are uniform on the sign vectors. -/
lemma identDistrib_vec (h : IsRademacherFamily μ (Sum.elim σ τ)) :
    IdentDistrib (fun ω y => σ y ω) (fun ω y => τ y ω) μ μ := by
  have hmσ : Measurable fun ω y => σ y ω := Measurable.of_eval fun y => (rademacher_inl h).measurable y
  have hmτ : Measurable fun ω y => τ y ω := Measurable.of_eval fun y => (rademacher_inr h).measurable y
  refine ⟨hmσ.aemeasurable, hmτ.aemeasurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hmσ hS, Measure.map_apply hmτ hS]
  have e : μ.real ((fun ω y => σ y ω) ⁻¹' S) = μ.real ((fun ω y => τ y ω) ⁻¹' S) := by
    change μ.real {ω | (fun y => σ y ω) ∈ S} = μ.real {ω | (fun y => τ y ω) ∈ S}
    rw [prob_eq_card (rademacher_inl h) fun x => x ∈ S, prob_eq_card (rademacher_inr h) fun x => x ∈ S]
  rw [measureReal_def, measureReal_def] at e
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 e

/-- `τ` and `σ` are independent. -/
lemma indepFun_vec (h : IsRademacherFamily μ (Sum.elim σ τ)) :
    IndepFun (fun ω y => τ y ω) (fun ω y => σ y ω) μ := by
  classical
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B _ _
  have key : μ.real ((fun ω y => τ y ω) ⁻¹' A ∩ (fun ω y => σ y ω) ⁻¹' B) =
      μ.real ((fun ω y => τ y ω) ⁻¹' A) * μ.real ((fun ω y => σ y ω) ⁻¹' B) := by
    change μ.real {ω | (fun y => τ y ω) ∈ A ∧ (fun y => σ y ω) ∈ B} =
      μ.real {ω | (fun y => τ y ω) ∈ A} * μ.real {ω | (fun y => σ y ω) ∈ B}
    have e1 := prob_eq_avg h fun s t => t ∈ A ∧ s ∈ B
    have e2 : ∀ p : κ → Bool, μ.real {ω | (fun z => τ z ω) ∈ A ∧ (fun y => pm (p y)) ∈ B} =
        (if (fun y => pm (p y)) ∈ B then 1 else 0) * μ.real {ω | (fun z => τ z ω) ∈ A} := by
      intro p
      by_cases hp : (fun y => pm (p y)) ∈ B
      · simp [hp]
      · simp [hp]
    have e3 := prob_eq_card (rademacher_inl h) fun x => x ∈ B
    rw [e1, Finset.sum_congr rfl fun p _ => e2 p, ← Finset.sum_mul, e3, Finset.sum_boole]
    ring
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul] at key
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 key

end Copy

end

end QAlgLib.LIUQDRIFT
