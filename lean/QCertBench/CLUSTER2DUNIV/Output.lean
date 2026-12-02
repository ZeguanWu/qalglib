import QCertBench.CLUSTER2DUNIV.Concat

/-!
# CLUSTER2DUNIV: the output of a concatenation (proof)

RBB03 Eq. (68) for two gates on all logical qubits (`concatOutput`). By Eq. (67) (`concatenation`)
Scheme 1's operator of the composite is the second gate's after the first's, each read on
`C₁ ∪ C₂` (`liftOp_gOp`). The input read in on `C₁ ∪ C₂` is the first gate's read-in times `|+⟩` on
`C₂ ∖ C₁`; the first gate leaves `μ₁ · (U₁ |ψ⟩)` on its outputs, which is `μ₁` times the second
gate's read-in of `U₁ |ψ⟩`; the second gate then gives `μ₁ μ₂ · U₂ U₁ |ψ⟩`.
-/

namespace QCertBench.CLUSTER2DUNIV

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GRAPHSTATE QCertBench.GADGETTHM

noncomputable section

variable {d : ℕ}

local notation "ρ" => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma readIn_apply' {n : ℕ} {C : Finset (Site d)} (g : GateCluster C n) (ψ : State n)
    (x : VQubits C) : readIn g ψ x = ψ (fun i => x (g.inp i)) * ρ ^ (C.card - n) := by
  show ψ (fun i => x (g.inp i)) * ρ ^ (Fintype.card C - n) = _
  rw [Fintype.card_coe]

lemma card_le_of_gate {n : ℕ} {C : Finset (Site d)} (g : GateCluster C n) : n ≤ C.card := by
  simpa using Fintype.card_le_of_embedding g.inp

lemma act_mul_apply' {n : ℕ} (U V : Op n) (ψ : State n) : act (U * V) ψ = act U (act V ψ) := by
  rw [act_mul]
  rfl

lemma entangler_eq_sub (C : Finset (Site d)) : entangler C = subEntangler C Finset.univ := by
  rw [entangler_eq, subEntangler_eq]
  congr 1
  funext x
  congr 1
  ext p
  simp [pairsIn]

/-- **RBB03 Eq. (68)** for two gates on all logical qubits. -/
theorem concatOutput : ConcatOutput := by
  intro d n C₁ C₂ g₁ g₂ hov r₁ r₂ s₁ s₂ U₁ U₂ hwire hA3 h49 hR₁ hR₂
  obtain ⟨μ₁, hμ₁, h₁⟩ := hR₁
  obtain ⟨μ₂, hμ₂, h₂⟩ := hR₂
  have hT₁ : C₁ ⊆ C₁ ∪ C₂ := Finset.subset_union_left
  have hT₂ : C₂ ⊆ C₁ ∪ C₂ := Finset.subset_union_right
  have hout : ∀ i, ((g₁.out i : C₁) : Site d) ∈ C₂ := fun i => by
    rw [hwire i]
    exact (g₂.inp i).2
  have hoff : ∀ a : C₁, a ∉ g₁.CO → a.1 ∉ C₂ := fun a ha h => by
    obtain ⟨i, hi⟩ := hov a.1 a.2 h
    exact ha (Finset.mem_map.2 ⟨i, Finset.mem_univ _, Subtype.ext hi⟩)
  have hinp : ∀ i, ((g₁.inp i : C₁) : Site d) ∉ C₂ := fun i => hoff _ fun h => by
    obtain ⟨j, -, hj⟩ := Finset.mem_map.1 h
    exact g₁.disj i j hj.symm
  have hCI : ∀ a : (C₁ ∪ C₂ : Finset (Site d)),
      a ∈ (seqGate g₁ g₂ hov).CI ↔ ∃ i, ((g₁.inp i : C₁) : Site d) = a.1 := by
    intro a
    simp only [GateCluster.CI, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
  have hCO : ∀ a : (C₁ ∪ C₂ : Finset (Site d)),
      a ∈ (seqGate g₁ g₂ hov).CO ↔ ∃ j, ((g₂.out j : C₂) : Site d) = a.1 := by
    intro a
    simp only [GateCluster.CO, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
  -- the patterns and outcomes agree with the gates'
  have hr₁ : ∀ a : C₁, a ∉ g₁.CO →
      fullDir (seqGate g₁ g₂ hov) (seqDir g₂ r₁ r₂) ⟨a.1, hT₁ a.2⟩ = fullDir g₁ r₁ a := by
    intro a ha
    by_cases hi : a ∈ g₁.CI
    · have hc : (⟨a.1, hT₁ a.2⟩ : (C₁ ∪ C₂ : Finset (Site d))) ∈ (seqGate g₁ g₂ hov).CI := by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hi
        exact (hCI _).2 ⟨i, rfl⟩
      simp only [fullDir, hc, hi, ite_true]
    · have hc : (⟨a.1, hT₁ a.2⟩ : (C₁ ∪ C₂ : Finset (Site d))) ∉ (seqGate g₁ g₂ hov).CI := fun h => by
        obtain ⟨i, hi'⟩ := (hCI _).1 h
        exact hi (Finset.mem_map.2 ⟨i, Finset.mem_univ _, Subtype.ext hi'⟩)
      simp only [fullDir, hc, hi, ite_false, seqDir, glue, dite_eq_right (hoff a ha)]
  have hs₁ : ∀ a : C₁, a ∉ g₁.CO → glue s₁ s₂ ⟨a.1, hT₁ a.2⟩ = s₁ a := fun a ha => by
    simp only [glue, dite_eq_right (hoff a ha)]
  have hr₂ : ∀ b : C₂, b ∉ g₂.CO →
      fullDir (seqGate g₁ g₂ hov) (seqDir g₂ r₁ r₂) ⟨b.1, hT₂ b.2⟩ = fullDir g₂ r₂ b := by
    intro b _
    have hc : (⟨b.1, hT₂ b.2⟩ : (C₁ ∪ C₂ : Finset (Site d))) ∉ (seqGate g₁ g₂ hov).CI := fun h => by
      obtain ⟨i, hi⟩ := (hCI _).1 h
      exact hinp i (hi ▸ b.2)
    simp only [fullDir, hc, ite_false, seqDir, glue, dite_eq_left b.2]
  have hs₂ : ∀ b : C₂, b ∉ g₂.CO → glue s₁ s₂ ⟨b.1, hT₂ b.2⟩ = s₂ b := fun b _ => by
    simp only [glue, dite_eq_left b.2]
  -- Eq. (67) on `C₁ ∪ C₂`
  have h67 := concatenation d (C₁ ∪ C₂) (img (C₁ ∪ C₂) C₁) (img (C₁ ∪ C₂) C₂)
    (Finset.univ.filter fun a => ∃ i, ((g₁.out i : C₁) : Site d) = a.1)
    (Finset.univ.filter fun a => ∃ i, ((g₂.inp i : C₂) : Site d) = a.1)
    (Finset.univ.filter fun a => ∃ j, ((g₂.out j : C₂) : Site d) = a.1)
    (fullDir (seqGate g₁ g₂ hov) (seqDir g₂ r₁ r₂)) (glue s₁ s₂)
    (fun a ha => by
      obtain ⟨i, hi⟩ := (Finset.mem_filter.1 ha).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi ▸ (g₁.out i).2⟩)
    (fun a ha => by
      obtain ⟨i, hi⟩ := (Finset.mem_filter.1 ha).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi ▸ (g₂.inp i).2⟩)
    (fun a ha => by
      obtain ⟨i, hi⟩ := (Finset.mem_filter.1 ha).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi ▸ (g₂.out i).2⟩)
    (Finset.disjoint_left.2 fun a ha hb => by
      obtain ⟨i, hi⟩ := (Finset.mem_filter.1 ha).2
      obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hb).2
      exact g₂.disj i j (Subtype.ext (hi.trans hj.symm)))
    (fun a ha => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 ha
      obtain ⟨i, hi⟩ := hov a.1 (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
      exact Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, i, (hwire i).symm.trans hi⟩⟩)
    (fun p hp h1 h2 => by
      obtain ⟨i, hi⟩ := (Finset.mem_filter.1 h1).2
      obtain ⟨j, hj⟩ := (Finset.mem_filter.1 h2).2
      apply hA3 i j
      have := (Finset.mem_filter.1 hp).2
      rwa [hwire i, hwire j, hi, hj])
    (fun p hp _ _ => by
      have hpg := (Finset.mem_filter.1 hp).2
      have hu1 := Finset.mem_union.1 p.1.2
      have hu2 := Finset.mem_union.1 p.2.2
      simp only [img, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases a2 : p.1.1 ∈ C₂ <;> by_cases b2 : p.2.1 ∈ C₂
      · exact Or.inr ⟨a2, b2⟩
      · by_cases a1 : p.1.1 ∈ C₁
        · exact Or.inl ⟨a1, hu2.resolve_right b2⟩
        · exact absurd hpg (h49 _ (hu2.resolve_right b2) b2 _ (hu1.resolve_left a1) a1).2
      · by_cases b1 : p.2.1 ∈ C₁
        · exact Or.inl ⟨hu1.resolve_right a2, b1⟩
        · exact absurd hpg (h49 _ (hu1.resolve_right a2) a2 _ (hu2.resolve_left b1) b1).1
      · exact Or.inl ⟨hu1.resolve_right a2, hu2.resolve_right b2⟩)
  have e1 : (Finset.univ.filter fun a : (C₁ ∪ C₂ : Finset (Site d)) =>
      ∃ h : a.1 ∈ C₁, (⟨a.1, h⟩ : C₁) ∉ g₁.CO) =
        img (C₁ ∪ C₂) C₁ \ Finset.univ.filter fun a => ∃ i, ((g₁.out i : C₁) : Site d) = a.1 := by
    ext a
    simp only [img, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      GateCluster.CO, Finset.mem_map]
    constructor
    · rintro ⟨h, hn⟩
      exact ⟨h, fun ⟨i, hi⟩ => hn ⟨i, Subtype.ext hi⟩⟩
    · rintro ⟨h, hn⟩
      exact ⟨h, fun ⟨i, hi⟩ => hn ⟨i, congrArg Subtype.val hi⟩⟩
  have e2 : (Finset.univ.filter fun a : (C₁ ∪ C₂ : Finset (Site d)) =>
      ∃ h : a.1 ∈ C₂, (⟨a.1, h⟩ : C₂) ∉ g₂.CO) =
        img (C₁ ∪ C₂) C₂ \ Finset.univ.filter fun a => ∃ j, ((g₂.out j : C₂) : Site d) = a.1 := by
    ext a
    simp only [img, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      GateCluster.CO, Finset.mem_map]
    constructor
    · rintro ⟨h, hn⟩
      exact ⟨h, fun ⟨i, hi⟩ => hn ⟨i, Subtype.ext hi⟩⟩
    · rintro ⟨h, hn⟩
      exact ⟨h, fun ⟨i, hi⟩ => hn ⟨i, congrArg Subtype.val hi⟩⟩
  have e3 : Finset.univ \ (seqGate g₁ g₂ hov).CO =
      (img (C₁ ∪ C₂) C₁ ∪ img (C₁ ∪ C₂) C₂) \
        ((Finset.univ.filter fun a => ∃ j, ((g₂.out j : C₂) : Site d) = a.1) ∪
          ((Finset.univ.filter fun a => ∃ i, ((g₁.out i : C₁) : Site d) = a.1) \
            (Finset.univ.filter fun a => ∃ i, ((g₂.inp i : C₂) : Site d) = a.1))) := by
    ext a
    have hu := Finset.mem_union.1 a.2
    simp only [img, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, hCO]
    constructor
    · intro h
      refine ⟨hu, fun h' => h'.elim h fun ⟨⟨i, hi⟩, hn⟩ => hn ⟨i, (hwire i).symm.trans hi⟩⟩
    · rintro ⟨-, h⟩ h'
      exact h (Or.inl h')
  have e4 : entangler (C₁ ∪ C₂) = subEntangler (C₁ ∪ C₂) (img (C₁ ∪ C₂) C₁ ∪ img (C₁ ∪ C₂) C₂) := by
    rw [entangler_eq_sub]
    congr 1
    ext a
    simp only [Finset.mem_univ, img, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact Finset.mem_union.1 a.2
  have hop : gOp (C₁ ∪ C₂) (seqGate g₁ g₂ hov) (seqDir g₂ r₁ r₂) (glue s₁ s₂) =
      liftOp hT₂ (gOp C₂ g₂ r₂ s₂) * liftOp hT₁ (gOp C₁ g₁ r₁ s₁) := by
    rw [gOp_eq, liftOp_gOp hT₂ g₂ r₂ s₂ _ _ hr₂ hs₂, liftOp_gOp hT₁ g₁ r₁ s₁ _ _ hr₁ hs₁, e1, e2,
      e3, e4, ← h67]
    simp only [Matrix.mul_assoc]
  -- the factor of the composite
  have hL : ∀ a : {a : C₁ // a ∉ g₁.CO}, inclL C₁ C₂ a.1 ∉ (seqGate g₁ g₂ hov).CO := fun a h => by
    obtain ⟨j, hj⟩ := (hCO _).1 h
    exact hoff a.1 a.2 (hj ▸ (g₂.out j).2)
  have hR : ∀ b : {b : C₂ // b ∉ g₂.CO}, inclR C₁ C₂ b.1 ∉ (seqGate g₁ g₂ hov).CO := fun b h => by
    obtain ⟨j, hj⟩ := (hCO _).1 h
    exact b.2 (Finset.mem_map.2 ⟨j, Finset.mem_univ _, Subtype.ext hj⟩)
  have hcard : (C₁ ∪ C₂).card + n = C₁.card + C₂.card := by
    have hi : C₁ ∩ C₂ = Finset.univ.image fun i => ((g₁.out i : C₁) : Site d) := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact hov a h1 h2
      · rintro ⟨i, rfl⟩
        exact ⟨(g₁.out i).2, hout i⟩
    rw [← Finset.card_union_add_card_inter, hi, Finset.card_image_of_injective _
      (fun i j h => g₁.out.injective (Subtype.ext h)), Finset.card_univ, Fintype.card_fin]
  have hn₁ := card_le_of_gate g₁
  have hn₂ := card_le_of_gate g₂
  refine ⟨fun xr => μ₁ (fun a => xr ⟨inclL C₁ C₂ a.1, hL a⟩) *
    μ₂ (fun b => xr ⟨inclR C₁ C₂ b.1, hR b⟩), ?_, fun ψ x => ?_⟩
  · obtain ⟨y₁, hy₁⟩ := Function.ne_iff.1 hμ₁
    obtain ⟨y₂, hy₂⟩ := Function.ne_iff.1 hμ₂
    intro h0
    have hne₂ : ∀ (a : {a : (C₁ ∪ C₂ : Finset (Site d)) // a ∉ (seqGate g₁ g₂ hov).CO})
        (h : a.1.1 ∈ C₂), (⟨a.1.1, h⟩ : C₂) ∉ g₂.CO := fun a h hc => by
      obtain ⟨j, -, hj⟩ := Finset.mem_map.1 hc
      exact a.2 ((hCO _).2 ⟨j, congrArg Subtype.val hj⟩)
    have hne₁ : ∀ (a : {a : (C₁ ∪ C₂ : Finset (Site d)) // a ∉ (seqGate g₁ g₂ hov).CO})
        (h : a.1.1 ∉ C₂), (⟨a.1.1, (Finset.mem_union.1 a.1.2).resolve_right h⟩ : C₁) ∉ g₁.CO :=
      fun a h hc => by
        obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hc
        exact h ((congrArg Subtype.val hi) ▸ hout i)
    have := congrFun h0 fun a => if h : a.1.1 ∈ C₂ then y₂ ⟨⟨a.1.1, h⟩, hne₂ a h⟩ else
      y₁ ⟨⟨a.1.1, (Finset.mem_union.1 a.1.2).resolve_right h⟩, hne₁ a h⟩
    simp only [Pi.zero_apply] at this
    rw [show (fun a : {a : C₁ // a ∉ g₁.CO} => (if h : (inclL C₁ C₂ a.1).1 ∈ C₂ then
        y₂ ⟨⟨(inclL C₁ C₂ a.1).1, h⟩, hne₂ ⟨_, hL a⟩ h⟩ else
        y₁ ⟨⟨(inclL C₁ C₂ a.1).1, _⟩, hne₁ ⟨_, hL a⟩ h⟩)) = y₁ from funext fun a => by
          rw [dite_eq_right (show ¬ ((inclL C₁ C₂ a.1 : (C₁ ∪ C₂ : Finset (Site d))) : Site d) ∈ C₂
            from hoff a.1 a.2)]
          rfl,
      show (fun b : {b : C₂ // b ∉ g₂.CO} => (if h : (inclR C₁ C₂ b.1).1 ∈ C₂ then
        y₂ ⟨⟨(inclR C₁ C₂ b.1).1, h⟩, hne₂ ⟨_, hR b⟩ h⟩ else
        y₁ ⟨⟨(inclR C₁ C₂ b.1).1, _⟩, hne₁ ⟨_, hR b⟩ h⟩)) = y₂ from funext fun b => by
          rw [dite_eq_left (show ((inclR C₁ C₂ b.1 : (C₁ ∪ C₂ : Finset (Site d))) : Site d) ∈ C₂
            from b.1.2)]
          rfl] at this
    exact mul_ne_zero hy₁ hy₂ this
  · rw [gadgetOut_eq, hop, VREG.vact_mul_apply]
    have hw : ∀ y, vact (liftOp hT₁ (gOp C₁ g₁ r₁ s₁)) (readIn (seqGate g₁ g₂ hov) ψ) y =
        μ₁ (fun a => y ⟨a.1.1, hT₁ a.1.2⟩) * readIn g₂ (act U₁ ψ) (res hT₂ y) := by
      intro y
      rw [vact_liftOp_prod hT₁ _ _ (fun _ => ρ ^ (C₂.card - n)) (readIn g₁ ψ) (fun y' => by
          rw [readIn_apply', readIn_apply',
            show (C₁ ∪ C₂).card - n = (C₂.card - n) + (C₁.card - n) by omega, pow_add]
          have hψ : ψ (fun i => y' ((seqGate g₁ g₂ hov).inp i)) =
              ψ (fun i => res hT₁ y' (g₁.inp i)) := rfl
          rw [hψ]
          ring) (fun _ _ _ => rfl) y,
        ← gadgetOut_eq, h₁ ψ (res hT₁ y), readIn_apply']
      have harg : (fun i => res hT₁ y (g₁.out i)) = fun i => res hT₂ y (g₂.inp i) := funext fun i =>
        congrArg y (Subtype.ext (hwire i))
      rw [harg]
      simp only [res]
      ring
    rw [vact_liftOp_prod hT₂ _ _ (fun y => μ₁ (fun a => y ⟨a.1.1, hT₁ a.1.2⟩))
      (readIn g₂ (act U₁ ψ)) hw (fun y y' hyy => by
        congr 1
        funext a
        exact hyy _ (hoff a.1 a.2)) x, ← gadgetOut_eq, h₂ (act U₁ ψ) (res hT₂ x),
      act_mul_apply', mul_assoc]
    rfl
end

end QCertBench.CLUSTER2DUNIV
