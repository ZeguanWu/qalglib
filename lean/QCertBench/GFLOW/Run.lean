import QCertBench.GFLOW.Block

/-!
# GFLOW: the run of the factors along the order

* `run_gblocks`: BKMP07 p. 9's "Finally", by induction along the product order (issue FLOW-1): from
  the state with the qubits of `pre` measured, the factors of the qubits of `post` measure them all
  with outcome `+`, up to one phase for the whole run that does not depend on the input.
* `braSt_eq_gflowMap`: with every non-output measured, the state is `U_G ψ`.
* `withAngles_gflowPattern`: changing the angles of the pattern gives the pattern of the new angles.
-/

namespace QCertBench.GFLOW

open QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.PATTERNSEM
  QCertBench.FLOW QCertBench.CIRCUIT

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma liveAfter_gflowCmds (og : OpenGraph V) [DecidableRel og.G.Adj] (lam : PlaneAssignment V)
    (g : V → Finset V) (α : V → ℝ) (S : Finset V) (i : V) :
    liveAfter (gflowCmds og lam g α i) S = S.erase i := by
  show liveAfter (((oddNbhd og.G (g i)).toList.map fun k => Cmd.Z k (Signal.out i)) ++
    (((g i).erase i).toList.map fun k => Cmd.X k (Signal.out i))) (S.erase i) = S.erase i
  rw [liveAfter_append, liveAfter_map_Z, liveAfter_map_X]

lemma liveAfter_gblocks (og : OpenGraph V) [DecidableRel og.G.Adj] (lam : PlaneAssignment V)
    (g : V → Finset V) (α : V → ℝ) :
    ∀ (l : List V) (S : Finset V), liveAfter (l.flatMap (gflowCmds og lam g α)) S = S \ l.toFinset
  | [], S => by simp
  | i :: l, S => by
    rw [List.flatMap_cons, liveAfter_append, liveAfter_gflowCmds, liveAfter_gblocks og lam g α l]
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert,
      List.mem_toFinset]
    tauto

/-- **The run of the factors along the order** (BKMP07 p. 9, "Finally"; FLOW-1): from the state with
the qubits of `pre` measured, the factors of the qubits of `post` measure them all with outcome `+`,
up to a phase `c` that depends only on the outcomes. -/
theorem run_gblocks (og : OpenGraph V) [DecidableRel og.G.Adj] {lam : PlaneAssignment V}
    {g : V → Finset V} {gt : V → V → Prop} {ord : List V} (α : V → ℝ) (σ : V → Fin 2)
    (hg : IsGFlow og lam g gt) (hyz : AllYZ og lam) (hord : IsMeasOrder og gt ord) :
    ∀ (post pre : List V), pre ++ post = ord → ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ (S : Finset V), S = Finset.univ \ pre.toFinset → ∀ ψ : Reg og.I,
        run σ (post.flatMap (gflowCmds og lam g α)) S (braSt (plusKets lam α) S (entPrep og ψ)) =
          c • castReg (Finset.univ \ ord.toFinset) (liveAfter (post.flatMap (gflowCmds og lam g α)) S)
            (braSt (plusKets lam α) (Finset.univ \ ord.toFinset) (entPrep og ψ))
  | [], pre, h => by
    refine ⟨1, by simp, fun S hS ψ => ?_⟩
    rw [List.append_nil] at h
    subst h
    subst hS
    rw [one_smul]
    exact (castReg_self _ _).symm
  | i :: post, pre, h => by
    obtain ⟨hnd, hmem, hpw⟩ := hord
    have hnd' : (pre ++ i :: post).Nodup := h ▸ hnd
    have hpw' : (pre ++ i :: post).Pairwise fun a b => ¬ gt a b := h ▸ hpw
    have hiord : i ∈ ord := h ▸ List.mem_append_right pre List.mem_cons_self
    have hiO : i ∉ og.O := (hmem i).1 hiord
    obtain ⟨hgI, hG1, hG2, -, -, hG5⟩ := hg.2 i hiO
    obtain ⟨hig, hodd⟩ := hG5 (hyz i hiO)
    obtain ⟨ci, hci, hrun⟩ := run_gflowCmds og lam g α σ (hyz i hiO) hig hodd hgI
    obtain ⟨cr, hcr, hrest⟩ := run_gblocks og α σ hg hyz ⟨hnd, hmem, hpw⟩ post (pre ++ [i])
      (by rw [List.append_assoc, List.singleton_append, h])
    refine ⟨ci * cr, by rw [norm_mul, hci, hcr, one_mul], fun S hS ψ => ?_⟩
    have hipre : i ∉ pre := fun hp =>
      (List.disjoint_of_nodup_append hnd') hp List.mem_cons_self
    have hbefore : ∀ a ∈ pre, ¬ gt a i := fun a ha =>
      (List.pairwise_append.1 hpw').2.2 a ha i List.mem_cons_self
    have hfut : ∀ a, gt a i → a ∈ S := by
      intro a ha
      rw [hS]
      simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and]
      exact fun hap => hbefore a hap ha
    have hi : i ∈ S := by
      rw [hS]
      simpa using hipre
    have hZ : ∀ k ∈ oddNbhd og.G (g i), k ∈ S := fun k hk =>
      hfut k (hG2 k hk fun hki => hodd (hki ▸ hk))
    have hX : ∀ k ∈ g i, k ∈ S := by
      intro k hk
      by_cases hki : k = i
      · exact hki ▸ hi
      · exact hfut k (hG1 k hk hki)
    have hS' : S.erase i = Finset.univ \ (pre ++ [i]).toFinset := by
      rw [hS]
      ext a
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_append, List.mem_singleton]
      tauto
    have hQ : S.erase i = liveAfter (gflowCmds og lam g α i) S :=
      (liveAfter_gflowCmds og lam g α S i).symm
    rw [List.flatMap_cons, run_append, hrun S hi hZ hX ψ, map_smul, run_castReg_eq σ _ hQ,
      hrest (S.erase i) hS' ψ]
    simp only [map_smul, smul_smul]
    rw [castReg_braSt, castReg_braSt, castReg_braSt, castReg_braSt]
    all_goals
      simp only [liveAfter_append, liveAfter_gblocks, liveAfter_gflowCmds]
      try
        subst hS
        rw [← h]
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, true_and,
          List.mem_toFinset, List.mem_append, List.mem_cons]
        tauto

/-- With every non-output measured, the state is `U_G ψ`. -/
lemma braSt_eq_gflowMap (og : OpenGraph V) [DecidableRel og.G.Adj] (lam : PlaneAssignment V)
    (α : V → ℝ) (ψ : Reg og.I) :
    braSt (plusKets lam α) og.O (entPrep og ψ) = gflowMap og lam α ψ := by
  ext y
  rw [braSt_apply, gflowMap, braR_apply, ← Finset.sum_filter]
  let join : VQubits {a // a ∉ og.O} → VQubits V := fun y' a =>
    if h : a ∈ og.O then y ⟨a, h⟩ else y' ⟨a, h⟩
  have hjoin : ∀ y' : VQubits {a // a ∉ og.O},
      (fun a => (Sum.elim y y') ((splitEquiv og.O).symm a)) = join y' := by
    intro y'
    funext a
    by_cases ha : a ∈ og.O
    · simp [join, ha, splitEquiv, Equiv.sumCompl_symm_apply_of_pos ha]
    · simp [join, ha, splitEquiv, Equiv.sumCompl_symm_apply_of_neg ha]
  refine Finset.sum_bij' (fun z _ => fun a : {a // a ∉ og.O} => z a.1) (fun y' _ => join y')
    (fun _ _ => Finset.mem_univ _) (fun y' _ => ?_) (fun z hz => ?_) (fun y' _ => ?_)
    (fun z hz => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro a
    simp [join, a.2]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    funext a
    by_cases ha : a ∈ og.O
    · simp [join, ha, ← hz ⟨a, ha⟩]
    · simp [join, ha]
  · funext a
    simp [join, a.2]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hz' : join (fun a : {a // a ∉ og.O} => z a.1) = z := by
      funext a
      by_cases ha : a ∈ og.O
      · simp [join, ha, ← hz ⟨a, ha⟩]
      · simp [join, ha]
    rw [prodState_apply, relabel_apply, hjoin, hz', Complex.star_def, map_prod,
      Finset.prod_subtype og.Oᶜ (fun a => Finset.mem_compl)
        (fun a => starRingEnd ℂ (plusKets lam α a ![z a]))]
    rfl

/-- Changing the angles of BKMP07's pattern gives the pattern of the new angles. -/
lemma withAngles_gflowPattern (og : OpenGraph V) [DecidableRel og.G.Adj]
    (lam : PlaneAssignment V) (g : V → Finset V) (ord : List V) (α β : V → ℝ) :
    withAngles (gflowPattern og lam g ord α) β = gflowPattern og lam g ord β := by
  have hq : ∀ i, (gflowCmds og lam g α i).map (setAngle β) = gflowCmds og lam g β i := by
    intro i
    simp [gflowCmds, setAngle, List.map_map, Function.comp_def]
  simp only [withAngles, gflowPattern, OpenGraph.toPattern, List.map_append, List.map_flatMap, hq]
  congr 2
  all_goals simp [OpenGraph.prepCmds, OpenGraph.entCmds, List.map_map, Function.comp_def, setAngle]

end

end QCertBench.GFLOW
