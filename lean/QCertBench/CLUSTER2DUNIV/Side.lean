import QCertBench.CLUSTER2DUNIV.Output
import QCertBench.DENSITY.Basic

/-!
# CLUSTER2DUNIV: two gate simulations side by side (proof)

`sideBySide`: Eq. (67) with no shared qubit gives the composite's operator as the second gate's
after the first's; on a basis input `|z₁⟩|z₂⟩` the read-in is the product of the two gates'
read-ins, each gate acts on its own factor, and the output is `μ₁ μ₂ (U₁|z₁⟩)(U₂|z₂⟩)`, which is
`(U₁ ⊗ U₂)|z⟩` (item DENSITY's `kron_apply`); general inputs follow by linearity.
-/

namespace QCertBench.CLUSTER2DUNIV

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GRAPHSTATE QCertBench.GADGETTHM

noncomputable section

variable {d : ℕ}

local notation "ρ" => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

section Par

variable {n₁ n₂ : ℕ} {C₁ C₂ : Finset (Site d)} (g₁ : GateCluster C₁ n₁) (g₂ : GateCluster C₂ n₂)
  (h : Disjoint C₁ C₂)

lemma parGate_inp_castAdd (i : Fin n₁) :
    (parGate g₁ g₂ h).inp (Fin.castAdd n₂ i) = inclL C₁ C₂ (g₁.inp i) := by
  show Sum.elim _ _ (finSumFinEquiv.symm (Fin.castAdd n₂ i)) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

lemma parGate_inp_natAdd (j : Fin n₂) :
    (parGate g₁ g₂ h).inp (Fin.natAdd n₁ j) = inclR C₁ C₂ (g₂.inp j) := by
  show Sum.elim _ _ (finSumFinEquiv.symm (Fin.natAdd n₁ j)) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

lemma parGate_out_castAdd (i : Fin n₁) :
    (parGate g₁ g₂ h).out (Fin.castAdd n₂ i) = inclL C₁ C₂ (g₁.out i) := by
  show Sum.elim _ _ (finSumFinEquiv.symm (Fin.castAdd n₂ i)) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

lemma parGate_out_natAdd (j : Fin n₂) :
    (parGate g₁ g₂ h).out (Fin.natAdd n₁ j) = inclR C₁ C₂ (g₂.out j) := by
  show Sum.elim _ _ (finSumFinEquiv.symm (Fin.natAdd n₁ j)) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

lemma mem_parGate_CI (a : (C₁ ∪ C₂ : Finset (Site d))) :
    a ∈ (parGate g₁ g₂ h).CI ↔
      (∃ i, ((g₁.inp i : C₁) : Site d) = a.1) ∨ ∃ j, ((g₂.inp j : C₂) : Site d) = a.1 := by
  simp only [GateCluster.CI, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left k =>
      rw [parGate_inp_castAdd] at hi
      exact Or.inl ⟨k, congrArg Subtype.val hi⟩
    | right k =>
      rw [parGate_inp_natAdd] at hi
      exact Or.inr ⟨k, congrArg Subtype.val hi⟩
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨Fin.castAdd n₂ k, by rw [parGate_inp_castAdd]; exact Subtype.ext hk⟩
    · exact ⟨Fin.natAdd n₁ k, by rw [parGate_inp_natAdd]; exact Subtype.ext hk⟩

lemma mem_parGate_CO (a : (C₁ ∪ C₂ : Finset (Site d))) :
    a ∈ (parGate g₁ g₂ h).CO ↔
      (∃ i, ((g₁.out i : C₁) : Site d) = a.1) ∨ ∃ j, ((g₂.out j : C₂) : Site d) = a.1 := by
  simp only [GateCluster.CO, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left k =>
      rw [parGate_out_castAdd] at hi
      exact Or.inl ⟨k, congrArg Subtype.val hi⟩
    | right k =>
      rw [parGate_out_natAdd] at hi
      exact Or.inr ⟨k, congrArg Subtype.val hi⟩
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨Fin.castAdd n₂ k, by rw [parGate_out_castAdd]; exact Subtype.ext hk⟩
    · exact ⟨Fin.natAdd n₁ k, by rw [parGate_out_natAdd]; exact Subtype.ext hk⟩

end Par

lemma not_mem_CO_iff {n : ℕ} {C : Finset (Site d)} (g : GateCluster C n) (a : C) :
    a ∈ g.CO ↔ ∃ i, ((g.out i : C) : Site d) = a.1 := by
  simp only [GateCluster.CO, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩

/-- **Two gate simulations side by side** realize `U₁ ⊗ U₂`. -/
theorem sideBySide : SideBySide := by
  intro d n₁ n₂ C₁ C₂ g₁ g₂ h r₁ r₂ s₁ s₂ U₁ U₂ hedge hR₁ hR₂
  obtain ⟨μ₁, hμ₁, h₁⟩ := hR₁
  obtain ⟨μ₂, hμ₂, h₂⟩ := hR₂
  have hT₁ : C₁ ⊆ C₁ ∪ C₂ := Finset.subset_union_left
  have hT₂ : C₂ ⊆ C₁ ∪ C₂ := Finset.subset_union_right
  have h12 : ∀ a ∈ C₁, a ∉ C₂ := fun a ha hb => Finset.disjoint_left.1 h ha hb
  have h21 : ∀ b ∈ C₂, b ∉ C₁ := fun b hb ha => Finset.disjoint_left.1 h ha hb
  -- the patterns and outcomes agree with the gates'
  have hr₁ : ∀ a : C₁, a ∉ g₁.CO →
      fullDir (parGate g₁ g₂ h) (glue r₁ r₂) ⟨a.1, hT₁ a.2⟩ = fullDir g₁ r₁ a := by
    intro a _
    have hiff : (⟨a.1, hT₁ a.2⟩ : (C₁ ∪ C₂ : Finset (Site d))) ∈ (parGate g₁ g₂ h).CI ↔ a ∈ g₁.CI := by
      rw [mem_parGate_CI, GateCluster.CI, Finset.mem_map]
      simp only [Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
        · exact ⟨i, Subtype.ext hi⟩
        · exact absurd (hj ▸ (g₂.inp j).2) (h12 _ a.2)
      · rintro ⟨i, hi⟩
        exact Or.inl ⟨i, congrArg Subtype.val hi⟩
    by_cases hi : a ∈ g₁.CI
    · simp only [fullDir, hiff.2 hi, hi, ite_true]
    · simp only [fullDir, mt hiff.1 hi, hi, ite_false, glue, dite_eq_right (h12 _ a.2)]
  have hs₁ : ∀ a : C₁, a ∉ g₁.CO → glue s₁ s₂ ⟨a.1, hT₁ a.2⟩ = s₁ a := fun a _ => by
    simp only [glue, dite_eq_right (h12 _ a.2)]
  have hr₂ : ∀ b : C₂, b ∉ g₂.CO →
      fullDir (parGate g₁ g₂ h) (glue r₁ r₂) ⟨b.1, hT₂ b.2⟩ = fullDir g₂ r₂ b := by
    intro b _
    have hiff : (⟨b.1, hT₂ b.2⟩ : (C₁ ∪ C₂ : Finset (Site d))) ∈ (parGate g₁ g₂ h).CI ↔ b ∈ g₂.CI := by
      rw [mem_parGate_CI, GateCluster.CI, Finset.mem_map]
      simp only [Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
        · exact absurd (hi ▸ (g₁.inp i).2) (h21 _ b.2)
        · exact ⟨j, Subtype.ext hj⟩
      · rintro ⟨j, hj⟩
        exact Or.inr ⟨j, congrArg Subtype.val hj⟩
    by_cases hi : b ∈ g₂.CI
    · simp only [fullDir, hiff.2 hi, hi, ite_true]
    · simp only [fullDir, mt hiff.1 hi, hi, ite_false, glue, dite_eq_left b.2]
  have hs₂ : ∀ b : C₂, b ∉ g₂.CO → glue s₁ s₂ ⟨b.1, hT₂ b.2⟩ = s₂ b := fun b _ => by
    simp only [glue, dite_eq_left b.2]
  -- Eq. (67) with no shared qubit
  have h67 := concatenation d (C₁ ∪ C₂) (img (C₁ ∪ C₂) C₁) (img (C₁ ∪ C₂) C₂)
    (Finset.univ.filter fun a => ∃ i, ((g₁.out i : C₁) : Site d) = a.1) ∅
    (Finset.univ.filter fun a => ∃ j, ((g₂.out j : C₂) : Site d) = a.1)
    (fullDir (parGate g₁ g₂ h) (glue r₁ r₂)) (glue s₁ s₂)
    (fun a ha => by
      obtain ⟨i, hi⟩ := (Finset.mem_filter.1 ha).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi ▸ (g₁.out i).2⟩)
    (Finset.empty_subset _)
    (fun a ha => by
      obtain ⟨i, hi⟩ := (Finset.mem_filter.1 ha).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi ▸ (g₂.out i).2⟩)
    (Finset.disjoint_empty_left _)
    (fun a ha => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 ha
      exact absurd (Finset.mem_filter.1 h2).2 (h12 _ (Finset.mem_filter.1 h1).2))
    (fun p _ h1 => absurd h1 (Finset.notMem_empty _))
    (fun p hp _ _ => by
      have hpg := (Finset.mem_filter.1 hp).2
      have hu1 := Finset.mem_union.1 p.1.2
      have hu2 := Finset.mem_union.1 p.2.2
      simp only [img, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hu1 with a1 | a2 <;> rcases hu2 with b1 | b2
      · exact Or.inl ⟨a1, b1⟩
      · exact absurd hpg (hedge _ a1 _ b2).1
      · exact absurd hpg (hedge _ b1 _ a2).2
      · exact Or.inr ⟨a2, b2⟩)
  have e1 : (Finset.univ.filter fun a : (C₁ ∪ C₂ : Finset (Site d)) =>
      ∃ h : a.1 ∈ C₁, (⟨a.1, h⟩ : C₁) ∉ g₁.CO) =
        img (C₁ ∪ C₂) C₁ \ Finset.univ.filter fun a => ∃ i, ((g₁.out i : C₁) : Site d) = a.1 := by
    ext a
    simp only [img, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      not_mem_CO_iff, exists_prop]
  have e2 : (Finset.univ.filter fun a : (C₁ ∪ C₂ : Finset (Site d)) =>
      ∃ h : a.1 ∈ C₂, (⟨a.1, h⟩ : C₂) ∉ g₂.CO) =
        img (C₁ ∪ C₂) C₂ \ Finset.univ.filter fun a => ∃ j, ((g₂.out j : C₂) : Site d) = a.1 := by
    ext a
    simp only [img, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      not_mem_CO_iff, exists_prop]
  have e3 : Finset.univ \ (parGate g₁ g₂ h).CO =
      (img (C₁ ∪ C₂) C₁ ∪ img (C₁ ∪ C₂) C₂) \
        ((Finset.univ.filter fun a => ∃ j, ((g₂.out j : C₂) : Site d) = a.1) ∪
          ((Finset.univ.filter fun a => ∃ i, ((g₁.out i : C₁) : Site d) = a.1) \ ∅)) := by
    ext a
    have hu := Finset.mem_union.1 a.2
    simp only [img, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, mem_parGate_CO, Finset.notMem_empty, not_false_eq_true, and_true]
    tauto
  have e4 : entangler (C₁ ∪ C₂) =
      subEntangler (C₁ ∪ C₂) (img (C₁ ∪ C₂) C₁ ∪ img (C₁ ∪ C₂) C₂) := by
    rw [entangler_eq_sub]
    congr 1
    ext a
    simp only [Finset.mem_univ, img, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact Finset.mem_union.1 a.2
  have hop : gOp (C₁ ∪ C₂) (parGate g₁ g₂ h) (glue r₁ r₂) (glue s₁ s₂) =
      liftOp hT₂ (gOp C₂ g₂ r₂ s₂) * liftOp hT₁ (gOp C₁ g₁ r₁ s₁) := by
    rw [gOp_eq, liftOp_gOp hT₂ g₂ r₂ s₂ _ _ hr₂ hs₂, liftOp_gOp hT₁ g₁ r₁ s₁ _ _ hr₁ hs₁, e1, e2,
      e3, e4, ← h67]
    simp only [Matrix.mul_assoc]
  -- the factor of the composite
  have hL : ∀ a : {a : C₁ // a ∉ g₁.CO}, inclL C₁ C₂ a.1 ∉ (parGate g₁ g₂ h).CO := fun a hc => by
    rcases (mem_parGate_CO g₁ g₂ h _).1 hc with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact a.2 ((not_mem_CO_iff g₁ a.1).2 ⟨i, hi⟩)
    · exact h12 _ a.1.2 (hj ▸ (g₂.out j).2)
  have hR : ∀ b : {b : C₂ // b ∉ g₂.CO}, inclR C₁ C₂ b.1 ∉ (parGate g₁ g₂ h).CO := fun b hc => by
    rcases (mem_parGate_CO g₁ g₂ h _).1 hc with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact h12 _ (hi ▸ (g₁.out i).2) b.1.2
    · exact b.2 ((not_mem_CO_iff g₂ b.1).2 ⟨j, hj⟩)
  have hcard : (C₁ ∪ C₂).card = C₁.card + C₂.card := Finset.card_union_of_disjoint h
  have hn₁ := card_le_of_gate g₁
  have hn₂ := card_le_of_gate g₂
  refine ⟨fun xr => μ₁ (fun a => xr ⟨inclL C₁ C₂ a.1, hL a⟩) *
    μ₂ (fun b => xr ⟨inclR C₁ C₂ b.1, hR b⟩), ?_, fun ψ x => ?_⟩
  · obtain ⟨y₁, hy₁⟩ := Function.ne_iff.1 hμ₁
    obtain ⟨y₂, hy₂⟩ := Function.ne_iff.1 hμ₂
    intro h0
    have hne₂ : ∀ (a : {a : (C₁ ∪ C₂ : Finset (Site d)) // a ∉ (parGate g₁ g₂ h).CO})
        (hh : a.1.1 ∈ C₂), (⟨a.1.1, hh⟩ : C₂) ∉ g₂.CO := fun a hh hc =>
      a.2 ((mem_parGate_CO g₁ g₂ h _).2 (Or.inr ((not_mem_CO_iff g₂ _).1 hc)))
    have hne₁ : ∀ (a : {a : (C₁ ∪ C₂ : Finset (Site d)) // a ∉ (parGate g₁ g₂ h).CO})
        (hh : a.1.1 ∉ C₂), (⟨a.1.1, (Finset.mem_union.1 a.1.2).resolve_right hh⟩ : C₁) ∉ g₁.CO :=
      fun a hh hc => a.2 ((mem_parGate_CO g₁ g₂ h _).2 (Or.inl ((not_mem_CO_iff g₁ _).1 hc)))
    have := congrFun h0 fun a => if hh : a.1.1 ∈ C₂ then y₂ ⟨⟨a.1.1, hh⟩, hne₂ a hh⟩ else
      y₁ ⟨⟨a.1.1, (Finset.mem_union.1 a.1.2).resolve_right hh⟩, hne₁ a hh⟩
    simp only [Pi.zero_apply] at this
    rw [show (fun a : {a : C₁ // a ∉ g₁.CO} => (if hh : (inclL C₁ C₂ a.1).1 ∈ C₂ then
        y₂ ⟨⟨(inclL C₁ C₂ a.1).1, hh⟩, hne₂ ⟨_, hL a⟩ hh⟩ else
        y₁ ⟨⟨(inclL C₁ C₂ a.1).1, _⟩, hne₁ ⟨_, hL a⟩ hh⟩)) = y₁ from funext fun a => by
          rw [dite_eq_right (show ¬ ((inclL C₁ C₂ a.1 : (C₁ ∪ C₂ : Finset (Site d))) : Site d) ∈ C₂
            from h12 _ a.1.2)]
          rfl,
      show (fun b : {b : C₂ // b ∉ g₂.CO} => (if hh : (inclR C₁ C₂ b.1).1 ∈ C₂ then
        y₂ ⟨⟨(inclR C₁ C₂ b.1).1, hh⟩, hne₂ ⟨_, hR b⟩ hh⟩ else
        y₁ ⟨⟨(inclR C₁ C₂ b.1).1, _⟩, hne₁ ⟨_, hR b⟩ hh⟩)) = y₂ from funext fun b => by
          rw [dite_eq_left (show ((inclR C₁ C₂ b.1 : (C₁ ∪ C₂ : Finset (Site d))) : Site d) ∈ C₂
            from b.1.2)]
          rfl] at this
    exact mul_ne_zero hy₁ hy₂ this
  · -- basis inputs, then linearity
    have hket : ∀ z : Qubits (n₁ + n₂), gadgetOut (C₁ ∪ C₂) (parGate g₁ g₂ h) (glue r₁ r₂)
        (glue s₁ s₂) (ket z) x =
          (μ₁ (fun a => x (inclL C₁ C₂ a.1)) * μ₂ (fun b => x (inclR C₁ C₂ b.1))) *
            QCertBench.DENSITY.kron U₁ U₂ (fun i => x ((parGate g₁ g₂ h).out i)) z := by
      intro z
      rw [gadgetOut_eq, hop, VREG.vact_mul_apply]
      have hw : ∀ y, vact (liftOp hT₁ (gOp C₁ g₁ r₁ s₁)) (readIn (parGate g₁ g₂ h) (ket z)) y =
          (μ₁ (fun a => y ⟨a.1.1, hT₁ a.1.2⟩) *
            U₁ (fun i => y ⟨(g₁.out i).1, hT₁ (g₁.out i).2⟩) (fun i => z (Fin.castAdd n₂ i))) *
              readIn g₂ (ket fun j => z (Fin.natAdd n₁ j)) (res hT₂ y) := by
        intro y
        rw [vact_liftOp_prod hT₁ _ _ (fun y => readIn g₂ (ket fun j => z (Fin.natAdd n₁ j)) (res hT₂ y))
          (readIn g₁ (ket fun i => z (Fin.castAdd n₂ i))) (fun y' => ?_) (fun y y' hyy => ?_) y,
          ← gadgetOut_eq, h₁ _ (res hT₁ y), act_ket]
        · simp only [res]
          ring
        · rw [readIn_apply', readIn_apply', readIn_apply', ket_apply, ket_apply, ket_apply,
            show (C₁ ∪ C₂).card - (n₁ + n₂) = (C₂.card - n₂) + (C₁.card - n₁) by omega, pow_add]
          have hz : (fun i => y' ((parGate g₁ g₂ h).inp i)) = z ↔
              (fun i => res hT₁ y' (g₁.inp i)) = (fun i => z (Fin.castAdd n₂ i)) ∧
                (fun j => res hT₂ y' (g₂.inp j)) = fun j => z (Fin.natAdd n₁ j) := by
            constructor
            · rintro hz
              refine ⟨funext fun i => ?_, funext fun j => ?_⟩
              · rw [← hz]
                simp only [parGate_inp_castAdd]
                rfl
              · rw [← hz]
                simp only [parGate_inp_natAdd]
                rfl
            · rintro ⟨hz1, hz2⟩
              funext k
              induction k using Fin.addCases with
              | left i =>
                rw [parGate_inp_castAdd, ← congrFun hz1 i]
                rfl
              | right j =>
                rw [parGate_inp_natAdd, ← congrFun hz2 j]
                rfl
          by_cases h1 : (fun i => res hT₁ y' (g₁.inp i)) = (fun i => z (Fin.castAdd n₂ i)) <;>
            by_cases h2 : (fun j => res hT₂ y' (g₂.inp j)) = fun j => z (Fin.natAdd n₁ j)
          · rw [ite_eq_left (hz.2 ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
            ring
          · rw [ite_eq_right (fun h' => h2 (hz.1 h').2), ite_eq_right h2]
            ring
          · rw [ite_eq_right (fun h' => h1 (hz.1 h').1), ite_eq_right h1]
            ring
          · rw [ite_eq_right (fun h' => h1 (hz.1 h').1), ite_eq_right h1]
            ring
        · rw [show res hT₂ y = res hT₂ y' from funext fun b => hyy _ (h21 _ b.2)]
      rw [vact_liftOp_prod hT₂ _ _ (fun y => μ₁ (fun a => y ⟨a.1.1, hT₁ a.1.2⟩) *
          U₁ (fun i => y ⟨(g₁.out i).1, hT₁ (g₁.out i).2⟩) (fun i => z (Fin.castAdd n₂ i)))
        (readIn g₂ (ket fun j => z (Fin.natAdd n₁ j))) hw (fun y y' hyy => by
          have hk : ∀ a : C₁, y ⟨a.1, hT₁ a.2⟩ = y' ⟨a.1, hT₁ a.2⟩ := fun a => hyy _ (h12 _ a.2)
          rw [show (fun a : {a : C₁ // a ∉ g₁.CO} => y ⟨a.1.1, hT₁ a.1.2⟩) =
              fun a => y' ⟨a.1.1, hT₁ a.1.2⟩ from funext fun a => hk a.1,
            show (fun i => y ⟨(g₁.out i).1, hT₁ (g₁.out i).2⟩) =
              fun i => y' ⟨(g₁.out i).1, hT₁ (g₁.out i).2⟩ from funext fun i => hk _]) x,
        ← gadgetOut_eq, h₂ _ (res hT₂ x), act_ket]
      have hx : (fun i => x ((parGate g₁ g₂ h).out i)) =
          Fin.append (fun i => x ⟨(g₁.out i).1, hT₁ (g₁.out i).2⟩)
            (fun j => x ⟨(g₂.out j).1, hT₂ (g₂.out j).2⟩) := by
        funext k
        induction k using Fin.addCases with
        | left i =>
          rw [Fin.append_left, parGate_out_castAdd]
          rfl
        | right j =>
          rw [Fin.append_right, parGate_out_natAdd]
          rfl
      have hz : z = Fin.append (fun i => z (Fin.castAdd n₂ i)) (fun j => z (Fin.natAdd n₁ j)) :=
        Fin.append_castAdd_natAdd.symm
      conv_rhs => rw [hx, hz, QCertBench.DENSITY.kron_apply]
      rw [mul_mul_mul_comm]
      rfl
    rw [gadgetOut_eq, GateCluster.readIn_eq_sum (parGate g₁ g₂ h) ψ, map_sum]
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [act_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← gadgetOut_eq, hket z]
    ring

end

end QCertBench.CLUSTER2DUNIV
