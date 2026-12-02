import QCertBench.PATCOMPOSE.Frame

/-!
# PATCOMPOSE: the branch maps of a composite (proof)

DKP07 Theorem 1's proof (p. 12): the branch diagrams of `𝒫₁` and `𝒫₂` are pasted along
`𝔥_{O₁} = 𝔥_{I₂}`; "1) … preparation steps `p₂` in `𝒫₂` commute with all actions in `𝒫₁` since they
apply on disjoint sets of qubits, and 2) … no action taken in `𝒫₂` depends on the measurements
outcomes in `𝒫₁`."

* `implicitPrep_compose`: the composite prepares at the start what `𝒫₁` and `𝒫₂` prepare at the
  start (disjoint sets).
* `branchMap_compose`: the run of `𝒫₂𝒫₁` (item PATTERNSEM's `runCmds`: all preparations at the
  start, then `𝒫₁`'s commands, then `𝒫₂`'s) along a branch `s` is the run of `𝒫₁` along `s₁`, then
  that of `𝒫₂` along `s₂`. Step 1) is `run_frame` (`𝒫₁`'s commands beside `𝒫₂`'s prepared qubits);
  step 2) is `run_congr` (each pattern reads only its own measured qubits, `reads_measured`).
-/

namespace QCertBench.PATCOMPOSE

open Matrix QCertBench.VREG QCertBench.PATTERN QCertBench.PATTERNSEM

noncomputable section

variable {Q : Type*} [DecidableEq Q]

/-! ## Facts about one valid pattern -/

/-- A command of a valid pattern reads outcomes only of the measured qubits `V ∖ O`, and measures
only them. -/
lemma reads_measured {P : Pattern Q} (hP : P.Valid) {c : Cmd Q} (hc : c ∈ P.cmds) :
    (∀ a ∈ c.dom, a ∈ P.V \ P.O) ∧ ∀ i, c.measOf = some i → i ∈ P.V \ P.O := by
  rw [← P.measuredIn_eq hP.1 hP.2.1]
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hc
  exact ⟨fun a ha => P.measuredIn_take_subset k (hP.2.1.1 k hk ha),
    fun i hi => Pattern.mem_measuredIn.2 ⟨k, hk, hi⟩⟩

/-- The run of the preparations at the start (item PATTERNSEM's `startCmds`): `1/√2` per qubit. -/
lemma run_startCmds (σ : Q → Fin 2) (P : Pattern Q) (hsub : P.I ⊆ liveAfter (startCmds P) P.I)
    (v : Reg P.I) (z : VQubits {a // a ∈ liveAfter (startCmds P) P.I}) :
    run σ (startCmds P) P.I v z =
      v (res hsub z) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ P.implicitPrep.card := by
  rw [← Finset.length_toList]
  exact run_preps σ P.implicitPrep.toList P.I (Finset.nodup_toList _)
    (fun a ha => ((P.mem_implicitPrep).1 (Finset.mem_toList.1 ha)).2.1) hsub v z

/-- The preparations at the start read no outcome. -/
lemma run_startCmds_congr (σ σ' : Q → Fin 2) (P : Pattern Q) :
    run σ (startCmds P) P.I = run σ' (startCmds P) P.I :=
  run_map_N σ σ' P.implicitPrep.toList P.I

/-- The run of a pattern: the preparations at the start, then its commands. -/
lemma run_runCmds_apply (σ : Q → Fin 2) (P : Pattern Q) (v : Reg P.I)
    (h : liveAfter P.cmds (liveAfter (startCmds P) P.I) ⊆ liveAfter (runCmds P) P.I)
    (z : VQubits {a // a ∈ liveAfter (runCmds P) P.I}) :
    run σ (runCmds P) P.I v z =
      run σ P.cmds (liveAfter (startCmds P) P.I) (run σ (startCmds P) P.I v) (res h z) :=
  run_append_apply σ (startCmds P) P.cmds P.I v h z

lemma liveAfter_startCmds' (P : Pattern Q) :
    liveAfter (startCmds P) P.I = P.I ∪ P.implicitPrep := by
  rw [liveAfter_startCmds, P.live_zero]

lemma I_subset_start (P : Pattern Q) : P.I ⊆ liveAfter (startCmds P) P.I := by
  rw [liveAfter_startCmds']
  exact Finset.subset_union_left

/-- The run of a pattern's commands, from its start, ends on its outputs. -/
lemma liveAfter_cmds {P : Pattern Q} (hP : P.Valid) :
    liveAfter P.cmds (liveAfter (startCmds P) P.I) = P.O := by
  rw [← liveAfter_append]
  exact (runCmds_facts P hP).2.1

/-! ## Facts about composable patterns -/

section Composable

variable {P₁ P₂ : Pattern Q}

lemma mem_O₁_of_mem (hc : Composable P₁ P₂) {a : Q} (ha₁ : a ∈ P₁.V) (ha₂ : a ∈ P₂.V) :
    a ∈ P₁.O := by
  rw [← hc.1]
  exact Finset.mem_inter.2 ⟨ha₁, ha₂⟩

lemma mem_I₂_iff (hc : Composable P₁ P₂) {a : Q} : a ∈ P₂.I ↔ a ∈ P₁.O := by
  rw [hc.2]

/-- `𝒫₂`'s qubits prepared at the start are not in `V₁`. -/
lemma not_mem_V₁_of_implicitPrep₂ (hc : Composable P₁ P₂) {a : Q} (ha : a ∈ P₂.implicitPrep) :
    a ∉ P₁.V := fun ha₁ => by
  obtain ⟨ha₂, haI, -⟩ := (P₂.mem_implicitPrep).1 ha
  exact haI ((mem_I₂_iff hc).2 (mem_O₁_of_mem hc ha₁ ha₂))

/-- **The composite prepares at the start what `𝒫₁` and `𝒫₂` do.** -/
theorem implicitPrep_compose (h₁ : P₁.Valid) (h₂ : P₂.Valid) (hc : Composable P₁ P₂) :
    (compose P₂ P₁).implicitPrep = P₁.implicitPrep ∪ P₂.implicitPrep := by
  have hpre : preparedIn (P₁.cmds ++ P₂.cmds) = preparedIn P₁.cmds ∪ preparedIn P₂.cmds := by
    simp [preparedIn, List.filterMap_append, List.toFinset_append]
  ext x
  rw [Finset.mem_union, (compose P₂ P₁).mem_implicitPrep, P₁.mem_implicitPrep,
    P₂.mem_implicitPrep]
  show (x ∈ P₁.V ∪ P₂.V ∧ x ∉ P₁.I ∧ x ∉ preparedIn (P₁.cmds ++ P₂.cmds)) ↔ _
  rw [hpre, Finset.mem_union, Finset.mem_union, not_or]
  constructor
  · rintro ⟨hV | hV, hI, hp₁, hp₂⟩
    · exact Or.inl ⟨hV, hI, hp₁⟩
    · by_cases hV₁ : x ∈ P₁.V
      · exact Or.inl ⟨hV₁, hI, hp₁⟩
      · exact Or.inr ⟨hV, fun h => hV₁ (h₁.1.2.1 ((mem_I₂_iff hc).1 h)), hp₂⟩
  · rintro (⟨hV, hI, hp₁⟩ | ⟨hV, hI, hp₂⟩)
    · refine ⟨Or.inl hV, hI, hp₁, fun h => ?_⟩
      exact P₂.not_mem_I_of_mem_preparedIn h₂.2.2 h
        ((mem_I₂_iff hc).2 (mem_O₁_of_mem hc hV (P₂.preparedIn_subset h₂.1 h)))
    · have hV₁ : x ∉ P₁.V := fun h => hI ((mem_I₂_iff hc).2 (mem_O₁_of_mem hc h hV))
      exact ⟨Or.inr hV, fun h => hV₁ (h₁.1.1 h), fun h => hV₁ (P₁.preparedIn_subset h₁.1 h), hp₂⟩

lemma disjoint_implicitPrep (hc : Composable P₁ P₂) :
    Disjoint P₁.implicitPrep P₂.implicitPrep :=
  Finset.disjoint_left.2 fun _ ha₁ ha₂ =>
    not_mem_V₁_of_implicitPrep₂ hc ha₂ ((P₁.mem_implicitPrep).1 ha₁).1

/-- `𝒫₁`'s commands do not touch `𝒫₂`'s qubits prepared at the start (DKP07: "they apply on
disjoint sets of qubits"). -/
lemma avoids_implicitPrep₂ (h₁ : P₁.Valid) (hc : Composable P₁ P₂) :
    ∀ c ∈ P₁.cmds, Disjoint c.qubits P₂.implicitPrep :=
  fun c hc' => Finset.disjoint_left.2 fun _ ha ha₂ =>
    not_mem_V₁_of_implicitPrep₂ hc ha₂ (h₁.1.2.2 c hc' ha)

lemma disjoint_start₁ (h₁ : P₁.Valid) (hc : Composable P₁ P₂) :
    Disjoint (liveAfter (startCmds P₁) P₁.I) P₂.implicitPrep := by
  rw [liveAfter_startCmds']
  refine Finset.disjoint_left.2 fun a ha ha₂ => not_mem_V₁_of_implicitPrep₂ hc ha₂ ?_
  rcases Finset.mem_union.1 ha with ha | ha
  · exact h₁.1.1 ha
  · exact ((P₁.mem_implicitPrep).1 ha).1

lemma start_compose (h₁ : P₁.Valid) (h₂ : P₂.Valid) (hc : Composable P₁ P₂) :
    liveAfter (startCmds (compose P₂ P₁)) (compose P₂ P₁).I =
      liveAfter (startCmds P₁) P₁.I ∪ P₂.implicitPrep := by
  rw [liveAfter_startCmds', liveAfter_startCmds', implicitPrep_compose h₁ h₂ hc,
    ← Finset.union_assoc]
  rfl

lemma mid_compose (h₁ : P₁.Valid) (h₂ : P₂.Valid) (hc : Composable P₁ P₂) :
    liveAfter (startCmds (compose P₂ P₁) ++ P₁.cmds) (compose P₂ P₁).I =
      liveAfter (startCmds P₂) P₂.I := by
  rw [liveAfter_append, start_compose h₁ h₂ hc,
    liveAfter_union _ _ _ (disjoint_start₁ h₁ hc) (avoids_implicitPrep₂ h₁ hc),
    liveAfter_cmds h₁, liveAfter_startCmds', hc.2]

lemma end_compose (h₁ : P₁.Valid) (h₂ : P₂.Valid) (hc : Composable P₁ P₂) :
    liveAfter ((startCmds (compose P₂ P₁) ++ P₁.cmds) ++ P₂.cmds) (compose P₂ P₁).I =
      (compose P₂ P₁).O := by
  rw [liveAfter_append, mid_compose h₁ h₂ hc, liveAfter_cmds h₂]
  rfl

/-! ## The branch maps -/

/-- **The branch maps of a composite** (DKP07 Theorem 1's proof): along a branch `s` of `𝒫₂𝒫₁` that
splits as `s₁`, `s₂`, the branch map is `A_{s₂} A_{s₁}` with `𝔥_{O₁} = 𝔥_{I₂}`. -/
theorem branchMap_compose (h₁ : P₁.Valid) (h₂ : P₂.Valid) (hc : Composable P₁ P₂)
    (s : Outcomes (compose P₂ P₁)) (s₁ : Outcomes P₁) (s₂ : Outcomes P₂)
    (hs : SplitsAs P₁ P₂ s s₁ s₂) (v : Reg P₁.I) :
    branchMap (compose P₂ P₁) s v = branchMap P₂ s₂ (castReg P₁.O P₂.I (branchMap P₁ s₁ v)) := by
  have hR1 := start_compose h₁ h₂ hc
  have hR2 := mid_compose h₁ h₂ hc
  have hRC := end_compose h₁ h₂ hc
  have hO₁ := (runCmds_facts P₁ h₁).2.1
  have hO₂ := (runCmds_facts P₂ h₂).2.1
  have hL₂ := liveAfter_cmds h₂
  -- step 2): each pattern reads only its own outcomes
  have hσ₁ : run (outcomeMap (compose P₂ P₁) s) P₁.cmds (liveAfter (startCmds P₁) P₁.I) =
      run (outcomeMap P₁ s₁) P₁.cmds (liveAfter (startCmds P₁) P₁.I) :=
    run_congr _ _ (fun c hc' a ha => (hs.1 a ((reads_measured h₁ hc').1 a ha)).symm)
      fun c hc' i hi => (hs.1 i ((reads_measured h₁ hc').2 i hi)).symm
  have hσ₂ : run (outcomeMap (compose P₂ P₁) s) P₂.cmds (liveAfter (startCmds P₂) P₂.I) =
      run (outcomeMap P₂ s₂) P₂.cmds (liveAfter (startCmds P₂) P₂.I) :=
    run_congr _ _ (fun c hc' a ha => (hs.2 a ((reads_measured h₂ hc').1 a ha)).symm)
      fun c hc' i hi => (hs.2 i ((reads_measured h₂ hc').2 i hi)).symm
  have hcard : (compose P₂ P₁).implicitPrep.card =
      P₁.implicitPrep.card + P₂.implicitPrep.card := by
    rw [implicitPrep_compose h₁ h₂ hc]
    exact Finset.card_union_of_disjoint (disjoint_implicitPrep hc)
  have hST : liveAfter (startCmds P₁) P₁.I ⊆
      liveAfter (startCmds (compose P₂ P₁)) (compose P₂ P₁).I := by
    rw [hR1]
    exact Finset.subset_union_left
  have hsubF : liveAfter P₁.cmds (liveAfter (startCmds P₁) P₁.I) ⊆
      liveAfter P₁.cmds (liveAfter (startCmds (compose P₂ P₁)) (compose P₂ P₁).I) := by
    rw [hR1, liveAfter_union _ _ _ (disjoint_start₁ h₁ hc) (avoids_implicitPrep₂ h₁ hc)]
    exact Finset.subset_union_left
  -- the preparations of the composite: those of `𝒫₁` beside those of `𝒫₂`
  have e0 : ∀ z, run (outcomeMap (compose P₂ P₁) s) (startCmds (compose P₂ P₁))
      (compose P₂ P₁).I v z =
        run (outcomeMap (compose P₂ P₁) s) (startCmds P₁) P₁.I v (res hST z) *
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ P₂.implicitPrep.card := by
    intro z
    rw [run_startCmds _ (compose P₂ P₁) (I_subset_start _) v z,
      run_startCmds _ P₁ (I_subset_start _) v (res hST z), hcard, pow_add, ← mul_assoc]
    rfl
  -- step 1): after `𝒫₁`'s commands, the state is `𝒫₁`'s output beside `𝒫₂`'s preparations
  have e1 : ∀ z, run (outcomeMap (compose P₂ P₁) s) (startCmds (compose P₂ P₁) ++ P₁.cmds)
      (compose P₂ P₁).I v z =
        run (outcomeMap (compose P₂ P₁) s) (startCmds P₂) P₂.I
          (castReg P₁.O P₂.I (branchMap P₁ s₁ v)) (res hR2.ge z) := by
    intro z
    rw [run_append_apply (outcomeMap (compose P₂ P₁) s) (startCmds (compose P₂ P₁)) P₁.cmds
        (compose P₂ P₁).I v (liveAfter_append _ _ _).ge z,
      run_frame _ P₁.cmds (liveAfter (startCmds P₁) P₁.I) P₂.implicitPrep
        (liveAfter (startCmds (compose P₂ P₁)) (compose P₂ P₁).I) hR1 (disjoint_start₁ h₁ hc)
        (avoids_implicitPrep₂ h₁ hc) hsubF _ _ _ hST e0,
      hσ₁, run_startCmds _ P₂ (I_subset_start _) _ (res hR2.ge z), castReg_apply hc.2,
      branchMap, LinearMap.comp_apply, castReg_apply hO₁,
      run_runCmds_apply _ P₁ v (liveAfter_append _ _ _).ge,
      run_startCmds_congr (outcomeMap P₁ s₁) (outcomeMap (compose P₂ P₁) s) P₁]
    rfl
  ext y
  have hlist : runCmds (compose P₂ P₁) = (startCmds (compose P₂ P₁) ++ P₁.cmds) ++ P₂.cmds :=
    (List.append_assoc _ _ _).symm
  have lhs : branchMap (compose P₂ P₁) s v y =
      run (outcomeMap (compose P₂ P₁) s) P₂.cmds
        (liveAfter (startCmds (compose P₂ P₁) ++ P₁.cmds) (compose P₂ P₁).I)
        (run (outcomeMap (compose P₂ P₁) s) (startCmds (compose P₂ P₁) ++ P₁.cmds)
          (compose P₂ P₁).I v) (res ((liveAfter_append _ _ _).ge.trans hRC.le) y) := by
    have h0 : branchMap (compose P₂ P₁) s v =
        castReg (liveAfter ((startCmds (compose P₂ P₁) ++ P₁.cmds) ++ P₂.cmds) (compose P₂ P₁).I)
          (compose P₂ P₁).O (run (outcomeMap (compose P₂ P₁) s)
            ((startCmds (compose P₂ P₁) ++ P₁.cmds) ++ P₂.cmds) (compose P₂ P₁).I v) :=
      branchMap_apply_eq hlist s v
    rw [h0, castReg_apply hRC]
    exact run_append_apply _ _ _ _ _ (liveAfter_append _ _ _).ge _
  have rhs : ∀ (u : Reg P₂.I) (y' : VQubits {a // a ∈ P₂.O}), branchMap P₂ s₂ u y' =
      run (outcomeMap P₂ s₂) P₂.cmds (liveAfter (startCmds P₂) P₂.I)
        (run (outcomeMap (compose P₂ P₁) s) (startCmds P₂) P₂.I u) (res hL₂.le y') := by
    intro u y'
    rw [branchMap, LinearMap.comp_apply, castReg_apply hO₂,
      run_runCmds_apply _ P₂ u (liveAfter_append _ _ _).ge,
      run_startCmds_congr (outcomeMap P₂ s₂) (outcomeMap (compose P₂ P₁) s) P₂]
    rfl
  rw [lhs, run_transport _ P₂.cmds hR2 hR2.ge
      (le_of_eq (congrArg (liveAfter P₂.cmds) hR2.symm)) _ _ e1, hσ₂]
  exact (rhs _ y).symm

end Composable

end

end QCertBench.PATCOMPOSE
