import QCertBench.CLUSTER2DUNIV.Lift

/-!
# CLUSTER2DUNIV: concatenating gate simulations (proof)

* `concatenation`: RBB03 Eq. (67), from the three steps of §II D: `P₁` and `S₂` commute (they act
  on different qubits, `siteProd_comm_diag`), the projectors combine (65), and the entanglers
  combine (66) because every edge of `C(g₁) ∪ C(g₂)` is in exactly one of them.
* `gOp_eq`, `liftOp_gOp`: Scheme 1's operator `P^{(C_I∪C_M)} S^{(C)}` of a gate simulation, and the
  same operator of a sub-cluster read on the whole cluster.
* `concatOutput`: RBB03 Eq. (68) for two gates: by Eq. (67) the composite's operator is the second
  gate's after the first's; the first acts on the input read in (a product of the first gate's
  read-in and `|+⟩` on the rest), and leaves the second gate's read-in of `U₁ |ψ_in⟩` times the
  first gate's factor.
-/

namespace QCertBench.CLUSTER2DUNIV

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GRAPHSTATE QCertBench.GADGETTHM

noncomputable section

/-! ## Eq. (67) -/

/-- **RBB03 Eq. (67).** -/
theorem concatenation : Concatenation := by
  intro d C T₁ T₂ O₁ I₂ O₂ r s hO₁ hI₂ hO₂ hIO hov hA3 h49
  have hcomm : GADGETTHM.measProj (T₁ \ O₁) r s * subEntangler C T₂ =
      subEntangler C T₂ * GADGETTHM.measProj (T₁ \ O₁) r s := by
    rw [subEntangler_eq, GADGETTHM.measProj]
    refine siteProd_comm_diag _ _ T₂ (fun a ha => ?_) (fun x y hxy => ?_)
    · have ha' : a ∉ T₁ \ O₁ := fun h => (Finset.mem_sdiff.1 h).2
        (Finset.mem_inter.1 (hov (Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 h).1, ha⟩))).1
      simp [ha']
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hp' := (Finset.mem_filter.1 hp).2
      simp only [czSign, hxy p.1 hp'.1, hxy p.2 hp'.2]
  have hdisj : Disjoint (T₂ \ O₂) (T₁ \ O₁) := by
    refine Finset.disjoint_left.2 fun a h2 h1 => (Finset.mem_sdiff.1 h1).2 ?_
    exact (Finset.mem_inter.1 (hov (Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 h1).1,
      (Finset.mem_sdiff.1 h2).1⟩))).1
  have hP : GADGETTHM.measProj (T₂ \ O₂) r s * GADGETTHM.measProj (T₁ \ O₁) r s =
      GADGETTHM.measProj ((T₁ ∪ T₂) \ (O₂ ∪ (O₁ \ I₂))) r s := by
    rw [measProj_mul_disjoint _ _ hdisj]
    congr 1
    ext a
    have h1 : a ∈ O₁ → a ∈ T₁ := fun h => hO₁ h
    have h2 : a ∈ I₂ → a ∈ T₂ := fun h => hI₂ h
    have h3 : a ∈ O₂ → a ∈ T₂ := fun h => hO₂ h
    have h4 : a ∈ I₂ → a ∉ O₂ := fun h h' => Finset.disjoint_left.1 hIO h h'
    have h5 : a ∈ T₁ → a ∈ T₂ → a ∈ O₁ ∧ a ∈ I₂ := fun ha hb =>
      Finset.mem_inter.1 (hov (Finset.mem_inter.2 ⟨ha, hb⟩))
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hpairs : pairsIn C (T₁ ∪ T₂) = pairsIn C T₂ ∪ pairsIn C T₁ := by
    ext p
    simp only [pairsIn, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hp, h1, h2⟩
      rcases h49 p hp (Finset.mem_union.2 h1) (Finset.mem_union.2 h2) with h | h
      · exact Or.inr ⟨hp, h⟩
      · exact Or.inl ⟨hp, h⟩
    · rintro (⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩)
      · exact ⟨hp, Or.inr h1, Or.inr h2⟩
      · exact ⟨hp, Or.inl h1, Or.inl h2⟩
  have hpdisj : Disjoint (pairsIn C T₂) (pairsIn C T₁) := by
    refine Finset.disjoint_left.2 fun p h2 h1 => ?_
    obtain ⟨hp, ha2, hb2⟩ := Finset.mem_filter.1 h2
    obtain ⟨-, ha1, hb1⟩ := Finset.mem_filter.1 h1
    exact hA3 p hp (Finset.mem_inter.1 (hov (Finset.mem_inter.2 ⟨ha1, ha2⟩))).2
      (Finset.mem_inter.1 (hov (Finset.mem_inter.2 ⟨hb1, hb2⟩))).2
  have hS : subEntangler C T₂ * subEntangler C T₁ = subEntangler C (T₁ ∪ T₂) := by
    rw [subEntangler_eq, subEntangler_eq, subEntangler_eq, Matrix.diagonal_mul_diagonal, hpairs]
    congr 1
    funext x
    rw [Finset.prod_union hpdisj]
  calc GADGETTHM.measProj (T₂ \ O₂) r s * subEntangler C T₂ * GADGETTHM.measProj (T₁ \ O₁) r s *
        subEntangler C T₁
      = GADGETTHM.measProj (T₂ \ O₂) r s * (subEntangler C T₂ * GADGETTHM.measProj (T₁ \ O₁) r s) *
          subEntangler C T₁ := by rw [Matrix.mul_assoc (GADGETTHM.measProj (T₂ \ O₂) r s)]
    _ = GADGETTHM.measProj (T₂ \ O₂) r s * GADGETTHM.measProj (T₁ \ O₁) r s *
          (subEntangler C T₂ * subEntangler C T₁) := by
        rw [← hcomm]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hP, hS]

/-! ## Scheme 1's operator -/

variable {d : ℕ}

/-- Scheme 1's operator `P^{(C_I)}_{x̂} P^{(C_M)} S^{(C)}` (RBB03 Eq. (44)). -/
def gOp {n : ℕ} (C : Finset (Site d)) (g : GateCluster C n) (r : C → EuclideanSpace ℝ (Fin 3))
    (s : C → Fin 2) : VOp C :=
  GADGETTHM.measProj g.CI (fun _ => xDir) s * GADGETTHM.measProj g.CM r s * entangler C

lemma gadgetOut_eq {n : ℕ} (C : Finset (Site d)) (g : GateCluster C n)
    (r : C → EuclideanSpace ℝ (Fin 3)) (s : C → Fin 2) (ψ : State n) :
    gadgetOut C g r s ψ = vact (gOp C g r s) (readIn g ψ) :=
  rfl

/-- The pattern of Scheme 1 on all measured qubits: `x̂` on the inputs, `r` on the body. -/
def fullDir {n : ℕ} {C : Finset (Site d)} (g : GateCluster C n) (r : C → EuclideanSpace ℝ (Fin 3)) :
    C → EuclideanSpace ℝ (Fin 3) :=
  fun a => if a ∈ g.CI then xDir else r a

lemma CI_CO_disjoint {n : ℕ} {C : Finset (Site d)} (g : GateCluster C n) : Disjoint g.CI g.CO := by
  refine Finset.disjoint_left.2 fun a ha hb => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨j, -, hj⟩ := Finset.mem_map.1 hb
  exact g.disj i j hj.symm

lemma measProj_CI_CM {n : ℕ} {C : Finset (Site d)} (g : GateCluster C n)
    (r : C → EuclideanSpace ℝ (Fin 3)) (s : C → Fin 2) :
    GADGETTHM.measProj g.CI (fun _ => xDir) s * GADGETTHM.measProj g.CM r s =
      GADGETTHM.measProj (Finset.univ \ g.CO) (fullDir g r) s := by
  have hd : Disjoint g.CI g.CM := Finset.disjoint_left.2 fun a ha hb =>
    (Finset.mem_sdiff.1 hb).2 (Finset.mem_union_left _ ha)
  rw [measProj_congr g.CI (r' := fullDir g r) (s' := s) (fun a ha => by simp [fullDir, ha])
      (fun _ _ => rfl),
    measProj_congr g.CM (r' := fullDir g r) (s' := s) (fun a ha => by
      have : a ∉ g.CI := fun h => (Finset.mem_sdiff.1 ha).2 (Finset.mem_union_left _ h)
      simp [fullDir, this]) (fun _ _ => rfl),
    measProj_mul_disjoint _ _ hd]
  congr 1
  ext a
  have hIO := CI_CO_disjoint g
  simp only [GateCluster.CM, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
  have : a ∈ g.CI → a ∉ g.CO := fun h h' => Finset.disjoint_left.1 hIO h h'
  tauto

lemma gOp_eq {n : ℕ} (C : Finset (Site d)) (g : GateCluster C n)
    (r : C → EuclideanSpace ℝ (Fin 3)) (s : C → Fin 2) :
    gOp C g r s = GADGETTHM.measProj (Finset.univ \ g.CO) (fullDir g r) s * entangler C := by
  rw [gOp, measProj_CI_CM]

/-- **Scheme 1's operator of a gate on `T ⊆ V`, read on `V`**: the projector on the image of
`T ∖ C_O` with any pattern and outcomes on `V` that agree with the gate's there, after `S^{(T)}`. -/
lemma liftOp_gOp {n : ℕ} {V T : Finset (Site d)} (hT : T ⊆ V) (g : GateCluster T n)
    (r : T → EuclideanSpace ℝ (Fin 3)) (s : T → Fin 2) (rV : V → EuclideanSpace ℝ (Fin 3))
    (sV : V → Fin 2) (hr : ∀ a : T, a ∉ g.CO → rV ⟨a.1, hT a.2⟩ = fullDir g r a)
    (hs : ∀ a : T, a ∉ g.CO → sV ⟨a.1, hT a.2⟩ = s a) :
    liftOp hT (gOp T g r s) =
      GADGETTHM.measProj (Finset.univ.filter fun a : V => ∃ h : a.1 ∈ T, (⟨a.1, h⟩ : T) ∉ g.CO)
        rV sV * subEntangler V (img V T) := by
  rw [gOp_eq, liftOp_mul, liftOp_entangler, GADGETTHM.measProj, liftOp_siteProd,
    GADGETTHM.measProj]
  congr 2
  funext a
  by_cases ha : a.1 ∈ T
  · rw [dite_eq_left ha]
    by_cases hc : (⟨a.1, ha⟩ : T) ∈ g.CO
    · have : a ∉ Finset.univ.filter fun a : V => ∃ h : a.1 ∈ T, (⟨a.1, h⟩ : T) ∉ g.CO := by
        simp [hc]
      simp [hc]
    · have : a ∈ Finset.univ.filter fun a : V => ∃ h : a.1 ∈ T, (⟨a.1, h⟩ : T) ∉ g.CO := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨ha, hc⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hc, not_false_eq_true, ite_true, this]
      rw [← hr _ hc, ← hs _ hc]
  · rw [dite_eq_right ha]
    have : a ∉ Finset.univ.filter fun a : V => ∃ h : a.1 ∈ T, (⟨a.1, h⟩ : T) ∉ g.CO := by
      simp [ha]
    rw [ite_eq_right this]

end

end QCertBench.CLUSTER2DUNIV
