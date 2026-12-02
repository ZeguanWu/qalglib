import QCertBench.KITAEVCHAIN.Lift

/-!
# KITAEVCHAIN: gluing (proof)

The claim `Gluing`, by RBB03's concatenation argument (Eqs. (58)–(68); item CLUSTER2DUNIV's proofs of
`Concatenation` and `ConcatOutput`), on a general graph and for a gate on some of the wires:
* the operator of the glued pattern is `lift_B(P_B S_B) · lift_A(P_A S_A)`: the measured qubits split
  into those of `A` and those of `B` (`glue_measured`), and `B`'s entangler commutes with `A`'s
  projector (`glue_op`);
* `A`'s output, as a function of the labels of `B`'s qubits, is `B`'s prepared state of a slice of
  `U_A ψ` (the wires of `σ` free, the others fixed);
* `B`'s realization acts slice by slice, which is `embed σ U_B` (`act_embed_apply`).
-/

namespace QCertBench.KITAEVCHAIN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GADGETTHM

noncomputable section

universe u

/-! ## A gate on some of the wires, slice by slice -/

section Slice

variable {n k : ℕ}

/-- The label of `n` wires that is `u` on the wires of `σ` and `z` on the others. -/
def mergeW (σ : Fin k ↪ Fin n) (z : Qubits n) (u : Qubits k) : Qubits n :=
  fun j => if h : ∃ i, σ i = j then u h.choose else z j

lemma mergeW_apply_σ (σ : Fin k ↪ Fin n) (z : Qubits n) (u : Qubits k) (i : Fin k) :
    mergeW σ z u (σ i) = u i := by
  have h : ∃ i', σ i' = σ i := ⟨i, rfl⟩
  rw [mergeW, dite_eq_left h, σ.injective h.choose_spec]

lemma mergeW_apply_off (σ : Fin k ↪ Fin n) (z : Qubits n) (u : Qubits k) (j : Fin n)
    (hj : ¬ ∃ i, σ i = j) : mergeW σ z u j = z j := by
  rw [mergeW, dite_eq_right hj]

/-- **A gate on the wires `σ` acts slice by slice**: `(embed σ U φ)(z) = (U φ_z)(z ∘ σ)`, with the slice
`φ_z(u) = φ(z with u on the wires of σ)`. -/
lemma act_embed_apply (σ : Fin k ↪ Fin n) (U : Op k) (φ : State n) (z : Qubits n) :
    act (embed σ U) φ z =
      act U (WithLp.toLp 2 fun u => φ (mergeW σ z u)) (fun i => z (σ i)) := by
  rw [act_apply, act_apply]
  simp only [embed, Matrix.of_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun y => fun i => y (σ i)) (fun u => mergeW σ z u)
    (fun _ _ => Finset.mem_univ _) (fun u _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj =>
      (mergeW_apply_off σ z u j fun ⟨i, hi⟩ => hj i hi).symm⟩) (fun y hy => ?_)
    (fun u _ => funext fun i => mergeW_apply_σ σ z u i) (fun y hy => ?_)
  · funext j
    by_cases hj : ∃ i, σ i = j
    · obtain ⟨i, rfl⟩ := hj
      exact mergeW_apply_σ σ z _ i
    · rw [mergeW_apply_off σ z _ j hj]
      exact (Finset.mem_filter.1 hy).2 j fun i hi => hj ⟨i, hi⟩
  · have hm : mergeW σ z (fun i => y (σ i)) = y := by
      funext j
      by_cases hj : ∃ i, σ i = j
      · obtain ⟨i, rfl⟩ := hj
        exact mergeW_apply_σ σ z _ i
      · rw [mergeW_apply_off σ z _ j hj]
        exact (Finset.mem_filter.1 hy).2 j fun i hi => hj ⟨i, hi⟩
    show U (fun i => z (σ i)) (fun i => y (σ i)) * φ y =
      U (fun i => z (σ i)) (fun i => y (σ i)) * φ (mergeW σ z fun i => y (σ i))
    rw [hm]

end Slice

/-! ## The glued pattern -/

variable {Q : Type u} [DecidableEq Q]

lemma mem_CO {n : ℕ} (P : OPat Q n) (a : P.C) : a ∈ P.CO ↔ ∃ j, (P.out j : Q) = a.1 := by
  simp only [OPat.CO, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, congrArg Subtype.val hj⟩, fun ⟨j, hj⟩ => ⟨j, Subtype.ext hj⟩⟩

section Glue

variable {n k : ℕ} (A : OPat Q n) (B : OPat Q k) (σ : Fin k ↪ Fin n)
  (hov : ∀ a ∈ A.C, a ∈ B.C → ∃ i, (A.out (σ i) : Q) = a)

lemma glue_out_σ (i : Fin k) : ((A.glue B σ hov).out (σ i) : Q) = B.out i := by
  have h : ∃ i', σ i' = σ i := ⟨i, rfl⟩
  show ((glueOut A B σ (σ i) : (A.C ∪ B.C : Finset Q)) : Q) = B.out i
  rw [glueOut, dite_eq_left h, σ.injective h.choose_spec]
  rfl

lemma glue_out_off (j : Fin n) (hj : ¬ ∃ i, σ i = j) : ((A.glue B σ hov).out j : Q) = A.out j := by
  show ((glueOut A B σ j : (A.C ∪ B.C : Finset Q)) : Q) = A.out j
  rw [glueOut, dite_eq_right hj]
  rfl

include hov in
lemma not_memB_of_not_CO (a : A.C) (ha : a ∉ A.CO) : a.1 ∉ B.C := fun h => by
  obtain ⟨i, hi⟩ := hov a.1 a.2 h
  exact ha ((mem_CO A a).2 ⟨σ i, hi⟩)

include hov in
lemma outA_not_memB (j : Fin n) (hj : ¬ ∃ i, σ i = j) : (A.out j : Q) ∉ B.C := fun h => by
  obtain ⟨i, hi⟩ := hov _ (A.out j).2 h
  exact hj ⟨i, A.out.injective (Subtype.ext hi)⟩


/-- The qubits of the glued pattern measured by `B`. -/
def measB : Finset (A.glue B σ hov).C :=
  Finset.univ.filter fun a => ∃ h : a.1 ∈ B.C, (⟨a.1, h⟩ : B.C) ∈ Finset.univ \ B.CO

/-- The qubits of the glued pattern measured by `A`. -/
def measA : Finset (A.glue B σ hov).C :=
  Finset.univ.filter fun a => ∃ h : a.1 ∈ A.C, (⟨a.1, h⟩ : A.C) ∈ Finset.univ \ A.CO

lemma mem_measB (a : (A.glue B σ hov).C) :
    a ∈ measB A B σ hov ↔ ∃ h : a.1 ∈ B.C, (⟨a.1, h⟩ : B.C) ∉ B.CO := by
  simp [measB]

lemma mem_measA (a : (A.glue B σ hov).C) :
    a ∈ measA A B σ hov ↔ ∃ h : a.1 ∈ A.C, (⟨a.1, h⟩ : A.C) ∉ A.CO := by
  simp [measA]

variable (hw : ∀ i, (A.out (σ i) : Q) = B.inp i)

include hw in
/-- **The measured qubits of the glued pattern** are those of `B` and those of `A`. -/
lemma glue_measured (a : (A.glue B σ hov).C) :
    a ∉ (A.glue B σ hov).CO ↔ a ∈ measB A B σ hov ∪ measA A B σ hov := by
  rw [mem_CO, Finset.mem_union, mem_measB, mem_measA]
  constructor
  · intro hG
    by_cases hb : a.1 ∈ B.C
    · refine Or.inl ⟨hb, fun hc => ?_⟩
      obtain ⟨i, hi⟩ := (mem_CO B _).1 hc
      exact hG ⟨σ i, (glue_out_σ A B σ hov i).trans hi⟩
    · have ha : a.1 ∈ A.C := (Finset.mem_union.1 a.2).resolve_right hb
      refine Or.inr ⟨ha, fun hc => ?_⟩
      obtain ⟨j, hj⟩ := (mem_CO A _).1 hc
      by_cases hjσ : ∃ i, σ i = j
      · obtain ⟨i, rfl⟩ := hjσ
        exact hb (hj ▸ (hw i).symm ▸ (B.inp i).2)
      · exact hG ⟨j, (glue_out_off A B σ hov j hjσ).trans hj⟩
  · rintro (⟨hb, hnb⟩ | ⟨ha, hna⟩) ⟨j, hj⟩
    · by_cases hjσ : ∃ i, σ i = j
      · obtain ⟨i, rfl⟩ := hjσ
        exact hnb ((mem_CO B _).2 ⟨i, (glue_out_σ A B σ hov i).symm.trans hj⟩)
      · exact outA_not_memB A B σ hov j hjσ ((glue_out_off A B σ hov j hjσ).symm.trans hj ▸ hb)
    · have hb : a.1 ∉ B.C := not_memB_of_not_CO A B σ hov ⟨a.1, ha⟩ hna
      by_cases hjσ : ∃ i, σ i = j
      · obtain ⟨i, rfl⟩ := hjσ
        exact hb ((glue_out_σ A B σ hov i).symm.trans hj ▸ (B.out i).2)
      · exact hna ((mem_CO A _).2 ⟨j, (glue_out_off A B σ hov j hjσ).symm.trans hj⟩)

include hw in
lemma glue_measured_eq :
    Finset.univ \ (A.glue B σ hov).CO = measB A B σ hov ∪ measA A B σ hov := by
  ext a
  rw [← glue_measured A B σ hov hw a]
  simp

lemma measB_measA_disjoint : Disjoint (measB A B σ hov) (measA A B σ hov) := by
  refine Finset.disjoint_left.2 fun a hb ha => ?_
  obtain ⟨hb, -⟩ := (mem_measB A B σ hov a).1 hb
  obtain ⟨ha, hna⟩ := (mem_measA A B σ hov a).1 ha
  exact not_memB_of_not_CO A B σ hov ⟨a.1, ha⟩ hna hb

lemma glue_subA : A.C ⊆ (A.glue B σ hov).C :=
  Finset.subset_union_left

lemma glue_subB : B.C ⊆ (A.glue B σ hov).C :=
  Finset.subset_union_right

include hw in
/-- **The operator of the glued pattern** (RBB03 Eq. (67)): `P S = lift_B(P_B S_B) · lift_A(P_A S_A)`. -/
lemma glue_op (hE : Disjoint A.E B.E) (r : Q → EuclideanSpace ℝ (Fin 3)) (s : Q → Fin 2) :
    GADGETTHM.measProj (Finset.univ \ (A.glue B σ hov).CO) (fun a => r a) (fun a => s a) *
        czProd (A.glue B σ hov).graph =
      liftOp (glue_subB A B σ hov)
          (GADGETTHM.measProj (Finset.univ \ B.CO) (fun a => r a) (fun a => s a) *
            czProd (edgeGraph B.C B.E)) *
        liftOp (glue_subA A B σ hov)
          (GADGETTHM.measProj (Finset.univ \ A.CO) (fun a => r a) (fun a => s a) *
            czProd (edgeGraph A.C A.E)) := by
  rw [liftOp_mul, liftOp_mul, liftOp_measProj, liftOp_measProj,
    liftOp_czProd _ _ B.edges_sub, liftOp_czProd _ _ A.edges_sub]
  have hB : (Finset.univ.filter fun a : (A.glue B σ hov).C =>
      ∃ h : a.1 ∈ B.C, (⟨a.1, h⟩ : B.C) ∈ Finset.univ \ B.CO) = measB A B σ hov := rfl
  have hA : (Finset.univ.filter fun a : (A.glue B σ hov).C =>
      ∃ h : a.1 ∈ A.C, (⟨a.1, h⟩ : A.C) ∈ Finset.univ \ A.CO) = measA A B σ hov := rfl
  rw [hB, hA]
  have hcomm : GADGETTHM.measProj (measA A B σ hov) (fun a => r a) (fun a => s a) *
      czProd (edgeGraph (A.glue B σ hov).C B.E) =
        czProd (edgeGraph (A.glue B σ hov).C B.E) *
          GADGETTHM.measProj (measA A B σ hov) (fun a => r a) (fun a => s a) := by
    rw [czProd_edgeGraph, GADGETTHM.measProj]
    refine CLUSTER2DUNIV.siteProd_comm_diag _ _
      (Finset.univ.filter fun a : (A.glue B σ hov).C => a.1 ∈ B.C) (fun a ha => ?_)
      (fun x y hxy => czProd_edgeGraph_diag_eq B.E B.edges_sub x y fun a ha =>
        hxy a (by simpa using ha))
    have hb : a.1 ∈ B.C := by simpa using ha
    have : a ∉ measA A B σ hov := fun h => by
      obtain ⟨ha', hna⟩ := (mem_measA A B σ hov a).1 h
      exact not_memB_of_not_CO A B σ hov ⟨a.1, ha'⟩ hna hb
    rw [ite_eq_right this]
  show GADGETTHM.measProj (Finset.univ \ (A.glue B σ hov).CO) (fun a => r a) (fun a => s a) *
      czProd (edgeGraph (A.glue B σ hov).C (A.E ∪ B.E)) = _
  rw [glue_measured_eq A B σ hov hw, Finset.union_comm A.E B.E, czProd_edgeGraph_union _ _ hE.symm,
    ← CLUSTER2DUNIV.measProj_mul_disjoint _ _ (measB_measA_disjoint A B σ hov)]
  calc GADGETTHM.measProj (measB A B σ hov) (fun a => r a) (fun a => s a) *
        GADGETTHM.measProj (measA A B σ hov) (fun a => r a) (fun a => s a) *
        (czProd (edgeGraph (A.glue B σ hov).C B.E) * czProd (edgeGraph (A.glue B σ hov).C A.E))
      = GADGETTHM.measProj (measB A B σ hov) (fun a => r a) (fun a => s a) *
          (GADGETTHM.measProj (measA A B σ hov) (fun a => r a) (fun a => s a) *
            czProd (edgeGraph (A.glue B σ hov).C B.E)) *
          czProd (edgeGraph (A.glue B σ hov).C A.E) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hcomm]
        simp only [Matrix.mul_assoc]

include hw in
/-- The qubits shared by `A` and `B` are `B`'s inputs. -/
lemma glue_card : (A.glue B σ hov).C.card + k = A.C.card + B.C.card := by
  have hi : A.C ∩ B.C = Finset.univ.image fun i => (B.inp i : Q) := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := hov a h1 h2
      exact ⟨i, (hw i).symm.trans hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨hw i ▸ (A.out (σ i)).2, (B.inp i).2⟩
  show (A.C ∪ B.C).card + k = _
  rw [← Finset.card_union_add_card_inter, hi, Finset.card_image_of_injective _
    (fun i j h => B.inp.injective (Subtype.ext h)), Finset.card_univ, Fintype.card_fin]

end Glue

/-! ## The claim -/

local notation "ρ" => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma card_ge {n : ℕ} (P : OPat Q n) : n ≤ P.C.card := by
  simpa using Fintype.card_le_of_embedding P.inp

/-- **The claim `Gluing`.** -/
theorem gluing : Gluing.{u} := by
  intro Q _ n k A B σ hov r s UA UB hw hE ⟨μA, hμA, hRA⟩ ⟨μB, hμB, hRB⟩
  have hA := glue_subA A B σ hov
  have hB := glue_subB A B σ hov
  have hcard := glue_card A B σ hov hw
  have hnA := card_ge A
  have hnB := card_ge B
  -- the non-outputs of `A` and `B` are non-outputs of the glued pattern
  have hLA : ∀ a : {a : A.C // a ∉ A.CO},
      (⟨a.1.1, hA a.1.2⟩ : (A.glue B σ hov).C) ∉ (A.glue B σ hov).CO := fun a =>
    (glue_measured A B σ hov hw _).2 (Finset.mem_union_right _ ((mem_measA A B σ hov _).2 ⟨a.1.2, a.2⟩))
  have hLB : ∀ b : {b : B.C // b ∉ B.CO},
      (⟨b.1.1, hB b.1.2⟩ : (A.glue B σ hov).C) ∉ (A.glue B σ hov).CO := fun b =>
    (glue_measured A B σ hov hw _).2 (Finset.mem_union_left _ ((mem_measB A B σ hov _).2 ⟨b.1.2, b.2⟩))
  refine ⟨fun w => μA (fun a => w ⟨⟨a.1.1, hA a.1.2⟩, hLA a⟩) * μB (fun b => w ⟨⟨b.1.1, hB b.1.2⟩, hLB b⟩),
    ?_, fun ψ x => ?_⟩
  · -- the factor is nonzero
    obtain ⟨yA, hyA⟩ := Function.ne_iff.1 hμA
    obtain ⟨yB, hyB⟩ := Function.ne_iff.1 hμB
    have hsplit : ∀ a : {a : (A.glue B σ hov).C // a ∉ (A.glue B σ hov).CO},
        (∀ hb : a.1.1 ∈ B.C, (⟨a.1.1, hb⟩ : B.C) ∉ B.CO) ∧
        (a.1.1 ∉ B.C → ∃ h : a.1.1 ∈ A.C, (⟨a.1.1, h⟩ : A.C) ∉ A.CO) := by
      intro a
      rcases Finset.mem_union.1 ((glue_measured A B σ hov hw a.1).1 a.2) with h | h
      · obtain ⟨hb, hnb⟩ := (mem_measB A B σ hov _).1 h
        exact ⟨fun _ => hnb, fun hb' => absurd hb hb'⟩
      · obtain ⟨ha, hna⟩ := (mem_measA A B σ hov _).1 h
        exact ⟨fun hb => absurd hb (not_memB_of_not_CO A B σ hov ⟨a.1.1, ha⟩ hna),
          fun _ => ⟨ha, hna⟩⟩
    let w : {a : (A.glue B σ hov).C // a ∉ (A.glue B σ hov).CO} → Fin 2 := fun a =>
      if hb : a.1.1 ∈ B.C then yB ⟨⟨a.1.1, hb⟩, (hsplit a).1 hb⟩ else
        yA ⟨⟨a.1.1, ((hsplit a).2 hb).1⟩, ((hsplit a).2 hb).2⟩
    have e1 : (fun a : {a : A.C // a ∉ A.CO} => w ⟨⟨a.1.1, hA a.1.2⟩, hLA a⟩) = yA := by
      funext a
      have hb : (a.1.1 : Q) ∉ B.C := not_memB_of_not_CO A B σ hov a.1 a.2
      simp only [w, dite_eq_right hb]
    have e2 : (fun b : {b : B.C // b ∉ B.CO} => w ⟨⟨b.1.1, hB b.1.2⟩, hLB b⟩) = yB := by
      funext b
      simp only [w, dite_eq_left b.1.2]
    intro h0
    have := congrFun h0 w
    simp only [Pi.zero_apply] at this
    rw [e1, e2] at this
    exact mul_ne_zero hyA hyB this
  · -- the slice of `U_A ψ` seen by `B`
    let zA : VQubits (A.glue B σ hov).C → Qubits n := fun y j => y ⟨(A.out j).1, hA (A.out j).2⟩
    let φ : VQubits (A.glue B σ hov).C → State k := fun y =>
      WithLp.toLp 2 fun u => act UA ψ (mergeW σ (zA y) u)
    have hslice : ∀ y : VQubits (A.glue B σ hov).C,
        mergeW σ (zA y) (fun i => res hB y (B.inp i)) = fun j => res hA y (A.out j) := by
      intro y
      funext j
      by_cases hj : ∃ i, σ i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [mergeW_apply_σ]
        exact congrArg y (Subtype.ext (hw i).symm)
      · rw [mergeW_apply_off σ _ _ j hj]
        rfl
    -- `A` first
    have hAstep : ∀ y, vact (liftOp hA (GADGETTHM.measProj (Finset.univ \ A.CO) (fun a => r a)
        (fun a => s a) * czProd (edgeGraph A.C A.E))) ((A.glue B σ hov).readIn ψ) y =
          μA (fun a => y ⟨a.1.1, hA a.1.2⟩) * B.readIn (φ y) (res hB y) := by
      intro y
      rw [vact_liftOp_prod hA _ _ (fun _ => ρ ^ (B.C.card - k)) (fun _ => A.readIn ψ) (fun y' => by
          rw [readIn_apply, readIn_apply,
            show (A.glue B σ hov).C.card - n = (B.C.card - k) + (A.C.card - n) by omega, pow_add]
          show ψ (fun i => y' ⟨(A.inp i).1, hA (A.inp i).2⟩) * _ = _
          simp only [res]
          ring) (fun _ _ _ => rfl) (fun _ _ _ => rfl) y]
      show ρ ^ (B.C.card - k) * A.output r s ψ (res hA y) = _
      rw [hRA ψ (res hA y), readIn_apply]
      show _ = _ * (act UA ψ (mergeW σ (zA y) fun i => res hB y (B.inp i)) * _)
      rw [hslice y]
      simp only [res]
      ring
    -- then `B`
    rw [OPat.output, glue_op A B σ hov hw hE r s, VREG.vact_mul_apply]
    rw [vact_liftOp_prod hB _ _ (fun y => μA (fun a => y ⟨a.1.1, hA a.1.2⟩))
      (fun y => B.readIn (φ y)) hAstep (fun y y' hyy => by
        show μA _ = μA _
        congr 1
        funext a
        exact hyy _ (not_memB_of_not_CO A B σ hov a.1 a.2))
      (fun y y' hyy => by
        have hm : ∀ u, mergeW σ (zA y) u = mergeW σ (zA y') u := fun u => funext fun j => by
          by_cases hj : ∃ i, σ i = j
          · obtain ⟨i, rfl⟩ := hj
            rw [mergeW_apply_σ, mergeW_apply_σ]
          · rw [mergeW_apply_off σ _ _ j hj, mergeW_apply_off σ _ _ j hj]
            exact hyy _ (outA_not_memB A B σ hov j hj)
        show B.readIn (φ y) = B.readIn (φ y')
        simp only [φ, hm]) x]
    show _ * B.output r s (φ x) (res hB x) = _
    rw [hRB (φ x) (res hB x), act_mul_apply, act_embed_apply]
    have hz1 : (fun i => x ((A.glue B σ hov).out (σ i))) = fun i => res hB x (B.out i) := by
      funext i
      exact congrArg x (Subtype.ext (glue_out_σ A B σ hov i))
    have hz2 : (WithLp.toLp 2 fun u => act UA ψ (mergeW σ (fun j => x ((A.glue B σ hov).out j)) u) :
        State k) = φ x := by
      have hm : ∀ u, mergeW σ (fun j => x ((A.glue B σ hov).out j)) u = mergeW σ (zA x) u :=
        fun u => funext fun j => by
          by_cases hj : ∃ i, σ i = j
          · obtain ⟨i, rfl⟩ := hj
            rw [mergeW_apply_σ, mergeW_apply_σ]
          · rw [mergeW_apply_off σ _ _ j hj, mergeW_apply_off σ _ _ j hj]
            exact congrArg x (Subtype.ext (glue_out_off A B σ hov j hj))
      simp only [φ, hm]
    rw [hz1, hz2]
    simp only [res]
    ring

end

end QCertBench.KITAEVCHAIN
