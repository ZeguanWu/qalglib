import QCertBench.GFLOW.Branch
import QCertBench.FLOW.Runnable

/-!
# GFLOW: the pattern is runnable and valid

BKMP07 p. 9: "Clearly, the generalized flow conditions make the following pattern a runnable one".
Each correction of a qubit `i` acts on a qubit of `Odd(g(i))` or `g(i) ∖ {i}`, which is in the future
of `i` by (G2′) or (G1) and is not `i` by (G5), so it is measured after `i` in the product order; its
signal `s_i` is measured just before. The list lemmas and the facts about `N_{I^c}` and `E_G` are item
FLOW's.
-/

namespace QCertBench.GFLOW

open QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.PATTERNSEM

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma measuredIn_gflowCmds (og : OpenGraph V) [DecidableRel og.G.Adj] (lam : PlaneAssignment V)
    (g : V → Finset V) (α : V → ℝ) (i : V) : measuredIn (gflowCmds og lam g α i) = {i} := by
  rw [gflowCmds, show (Cmd.M i (lam i) (α i) Signal.zero Signal.zero ::
      (((oddNbhd og.G (g i)).toList.map fun k => Cmd.Z k (Signal.out i)) ++
        (((g i).erase i).toList.map fun k => Cmd.X k (Signal.out i)))) =
      [Cmd.M i (lam i) (α i) Signal.zero Signal.zero] ++
        (((oddNbhd og.G (g i)).toList.map fun k => Cmd.Z k (Signal.out i)) ++
          (((g i).erase i).toList.map fun k => Cmd.X k (Signal.out i))) from rfl,
    FLOW.measuredIn_append,
    FLOW.measuredIn_eq_empty (l := _ ++ _) fun c hc => by
      simp only [List.mem_append, List.mem_map] at hc
      rcases hc with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩ <;> rfl]
  simp [measuredIn, Cmd.measOf]

lemma preparedIn_gflowCmds (og : OpenGraph V) [DecidableRel og.G.Adj] (lam : PlaneAssignment V)
    (g : V → Finset V) (α : V → ℝ) (i : V) : preparedIn (gflowCmds og lam g α i) = ∅ := by
  refine FLOW.preparedIn_eq_empty fun c hc => ?_
  simp only [gflowCmds, List.mem_cons, List.mem_append, List.mem_map] at hc
  rcases hc with rfl | ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩ <;> rfl

lemma measuredIn_gblocks (og : OpenGraph V) [DecidableRel og.G.Adj] (lam : PlaneAssignment V)
    (g : V → Finset V) (α : V → ℝ) :
    ∀ L : List V, measuredIn (L.flatMap (gflowCmds og lam g α)) = L.toFinset
  | [] => by simp [measuredIn]
  | i :: L => by
    rw [List.flatMap_cons, FLOW.measuredIn_append, measuredIn_gflowCmds,
      measuredIn_gblocks og lam g α L]
    simp

lemma preparedIn_gblocks (og : OpenGraph V) [DecidableRel og.G.Adj] (lam : PlaneAssignment V)
    (g : V → Finset V) (α : V → ℝ) :
    ∀ L : List V, preparedIn (L.flatMap (gflowCmds og lam g α)) = ∅
  | [] => by simp [preparedIn]
  | i :: L => by
    rw [List.flatMap_cons, FLOW.preparedIn_append, preparedIn_gflowCmds,
      preparedIn_gblocks og lam g α L]
    simp

/-- A command of the factor of `i`, with the commands before it in the factor: either the
measurement first, or a correction after it. -/
lemma gflowCmds_split (og : OpenGraph V) [DecidableRel og.G.Adj] (lam : PlaneAssignment V)
    (g : V → Finset V) (α : V → ℝ) (i : V) {u v : List (Cmd V)} {c : Cmd V}
    (h : gflowCmds og lam g α i = u ++ c :: v) :
    (u = [] ∧ c = Cmd.M i (lam i) (α i) Signal.zero Signal.zero) ∨
      (measuredIn u = {i} ∧
        ((∃ k ∈ oddNbhd og.G (g i), c = Cmd.Z k (Signal.out i)) ∨
          (∃ k ∈ (g i).erase i, c = Cmd.X k (Signal.out i)))) := by
  cases u with
  | nil =>
    simp only [gflowCmds, List.nil_append, List.cons.injEq] at h
    exact Or.inl ⟨rfl, h.1.symm⟩
  | cons d u' =>
    simp only [gflowCmds, List.cons_append, List.cons.injEq] at h
    obtain ⟨hd, hrest⟩ := h
    have hmem : ∀ x ∈ u' ++ c :: v, (∃ k ∈ oddNbhd og.G (g i), x = Cmd.Z k (Signal.out i)) ∨
        (∃ k ∈ (g i).erase i, x = Cmd.X k (Signal.out i)) := by
      intro x hx
      rw [← hrest] at hx
      simp only [List.mem_append, List.mem_map, Finset.mem_toList] at hx
      rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · exact Or.inl ⟨k, hk, rfl⟩
      · exact Or.inr ⟨k, hk, rfl⟩
    refine Or.inr ⟨?_, hmem c (by simp)⟩
    rw [show d :: u' = [d] ++ u' from rfl, FLOW.measuredIn_append, ← hd,
      FLOW.measuredIn_eq_empty (l := u') fun x hx => ?_]
    · simp [measuredIn, Cmd.measOf]
    · rcases hmem x (List.mem_append_left _ hx) with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩ <;> rfl

/-- **The commands of BKMP07's pattern, one by one** (the `(Y, Z)` case): for a command `c` with the
commands `l₁` before it, its signals are measured, its qubits are not measured and are inputs or
prepared (or it is a preparation), and a preparation is fresh. -/
theorem gflowPattern_split (og : OpenGraph V) [DecidableRel og.G.Adj] {lam : PlaneAssignment V}
    {g : V → Finset V} {gt : V → V → Prop} {ord : List V} (α : V → ℝ) (hg : IsGFlow og lam g gt)
    (hyz : AllYZ og lam) (hord : FLOW.IsMeasOrder og gt ord) (l₁ l₂ : List (Cmd V)) (c : Cmd V)
    (h : (gflowPattern og lam g ord α).cmds = l₁ ++ c :: l₂) :
    c.dom ⊆ measuredIn l₁ ∧
      (∀ q ∈ c.qubits, q ∉ measuredIn l₁ ∧ (c.prepOf ≠ none ∨ q ∈ og.I ∨ q ∈ preparedIn l₁)) ∧
      (∀ q ∈ c.prepOf, q ∉ og.I ∧ q ∉ preparedIn l₁) := by
  change og.prepCmds ++ og.entCmds ++ ord.flatMap (gflowCmds og lam g α) = l₁ ++ c :: l₂ at h
  rcases FLOW.split_append h.symm with ⟨v, hv⟩ | ⟨u, hu, hrest⟩
  · -- `c` is in `N_{I^c}` or `E_G`
    have hm : measuredIn l₁ = ∅ := by
      have := FLOW.measuredIn_prep_ent og
      rw [hv, FLOW.measuredIn_append] at this
      exact Finset.union_eq_empty.1 this |>.1
    rcases FLOW.split_append hv.symm with ⟨v', hv'⟩ | ⟨u, hu, hent⟩
    · -- a preparation `N_a`
      obtain ⟨a, ha, rfl⟩ := FLOW.mem_prepCmds (show c ∈ og.prepCmds by rw [hv']; simp)
      refine ⟨by simp [Cmd.dom], fun q hq => ⟨by simp [hm], Or.inl (by simp [Cmd.prepOf])⟩,
        fun q hq => ?_⟩
      simp only [Cmd.prepOf, Option.mem_def, Option.some.injEq] at hq
      subst hq
      refine ⟨ha, fun hq => ?_⟩
      have hnd : og.prepCmds.Nodup :=
        (Finset.nodup_toList _).map fun _ _ h => Cmd.N.inj h
      rw [hv'] at hnd
      exact (List.nodup_append.1 hnd).2.2 _ (FLOW.mem_preparedIn_iff.1 hq) _
        List.mem_cons_self rfl
    · -- an entangling command `E_ab`
      obtain ⟨a, b, hab, rfl⟩ := FLOW.mem_entCmds (show c ∈ og.entCmds by rw [hent]; simp)
      refine ⟨by simp [Cmd.dom], fun q _ => ⟨by simp [hm], ?_⟩, fun q hq => by
        simp [Cmd.prepOf] at hq⟩
      by_cases hqI : q ∈ og.I
      · exact Or.inr (Or.inl hqI)
      · refine Or.inr (Or.inr ?_)
        rw [hu, FLOW.preparedIn_append]
        exact Finset.mem_union_left _ (FLOW.mem_preparedIn_prep og hqI)
  · -- `c` is in the factor of a qubit `i` of the order
    obtain ⟨pre, i, post, u', v', hord', hgc, hu'⟩ := FLOW.split_flatMap _ ord u hrest.symm
    obtain ⟨hnd, hmem, hpw⟩ := hord
    rw [hord'] at hnd hpw
    have hiO : i ∉ og.O := (hmem i).1 (by rw [hord']; simp)
    obtain ⟨-, hG1, hG2, -, -, hG5⟩ := hg.2 i hiO
    obtain ⟨-, hodd⟩ := hG5 (hyz i hiO)
    have hipre : i ∉ pre := fun hp =>
      (List.disjoint_of_nodup_append hnd) hp List.mem_cons_self
    have hbefore : ∀ a ∈ pre, ¬ gt a i := fun a ha =>
      (List.pairwise_append.1 hpw).2.2 a ha i List.mem_cons_self
    have hm : measuredIn l₁ = pre.toFinset ∪ measuredIn u' := by
      rw [hu, hu', FLOW.measuredIn_append, FLOW.measuredIn_prep_ent, FLOW.measuredIn_append,
        measuredIn_gblocks, Finset.empty_union]
    have hprep : ∀ q, q ∉ og.I → q ∈ preparedIn l₁ := fun q hq => by
      rw [hu, FLOW.preparedIn_append]
      exact Finset.mem_union_left _ ((FLOW.preparedIn_prep_ent og q).2 hq)
    have hqubit : ∀ q, q ∈ og.I ∨ q ∈ preparedIn l₁ := fun q => by
      by_cases hq : q ∈ og.I
      · exact Or.inl hq
      · exact Or.inr (hprep q hq)
    have hlater : ∀ a, gt a i → a ∉ pre ∧ a ≠ i := fun a ha =>
      ⟨fun hap => hbefore a hap ha, fun hai => by subst hai; exact hg.1.irrefl a ha⟩
    rcases gflowCmds_split og lam g α i hgc with ⟨hu0, rfl⟩ | ⟨hmu, hc⟩
    · -- the measurement `M_i`
      subst hu0
      refine ⟨by simp [Cmd.dom, Signal.zero], fun q hq => ⟨?_, Or.inr (hqubit q)⟩,
        fun q hq => by simp [Cmd.prepOf] at hq⟩
      simp only [Cmd.qubits, Finset.mem_singleton] at hq
      subst hq
      rw [hm]
      simp [measuredIn, hipre]
    · -- a correction `Z_k^{s_i}` with `k ∈ Odd(g(i))`, or `X_k^{s_i}` with `k ∈ g(i) ∖ {i}`
      have hdom : (Signal.out i : Signal V).dom ⊆ measuredIn l₁ := by
        simp [Signal.out, hm, hmu]
      rcases hc with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · obtain ⟨hkp, hki⟩ := hlater k (hG2 k hk fun hki => hodd (hki ▸ hk))
        refine ⟨hdom, fun q hq => ⟨?_, Or.inr (hqubit q)⟩, fun q hq => by
          simp [Cmd.prepOf] at hq⟩
        simp only [Cmd.qubits, Finset.mem_singleton] at hq
        subst hq
        simp [hm, hmu, hkp, hki]
      · rw [Finset.mem_erase] at hk
        obtain ⟨hkp, hki⟩ := hlater k (hG1 k hk.2 hk.1)
        refine ⟨hdom, fun q hq => ⟨?_, Or.inr (hqubit q)⟩, fun q hq => by
          simp [Cmd.prepOf] at hq⟩
        simp only [Cmd.qubits, Finset.mem_singleton] at hq
        subst hq
        simp [hm, hmu, hkp, hki]

/-- **Runnability and validity** (BKMP07 Theorem 2, the `(Y, Z)` case): the pattern is runnable
((R0)–(R2)) and valid. -/
theorem gflowRunnable_of (og : OpenGraph V) [DecidableRel og.G.Adj] {lam : PlaneAssignment V}
    {g : V → Finset V} {gt : V → V → Prop} {ord : List V} (α : V → ℝ) (hg : IsGFlow og lam g gt)
    (hyz : AllYZ og lam) (hord : FLOW.IsMeasOrder og gt ord) :
    (gflowPattern og lam g ord α).Runnable ∧ (gflowPattern og lam g ord α).Valid := by
  have key := fun k (hk : k < (gflowPattern og lam g ord α).cmds.length) =>
    gflowPattern_split og α hg hyz hord _ _ _ (FLOW.getElem_split _ k hk)
  have hmeas : measuredIn (gflowPattern og lam g ord α).cmds = ord.toFinset := by
    show measuredIn (og.prepCmds ++ og.entCmds ++ ord.flatMap (gflowCmds og lam g α)) = _
    rw [FLOW.measuredIn_append, FLOW.measuredIn_prep_ent, measuredIn_gblocks, Finset.empty_union]
  have hprep : ∀ a, a ∈ preparedIn (gflowPattern og lam g ord α).cmds ↔ a ∉ og.I := by
    intro a
    show a ∈ preparedIn (og.prepCmds ++ og.entCmds ++ ord.flatMap (gflowCmds og lam g α)) ↔ _
    rw [FLOW.preparedIn_append, preparedIn_gblocks, Finset.union_empty, FLOW.preparedIn_prep_ent]
  have hR2 : (gflowPattern og lam g ord α).R2 := fun i _ =>
    ⟨by rw [hmeas, List.mem_toFinset]; exact hord.2.1 i, hprep i⟩
  have hD0 : (gflowPattern og lam g ord α).D0 := fun k hk => (key k hk).1
  have hR1 : (gflowPattern og lam g ord α).R1 := fun k hk q hq =>
    ⟨((key k hk).2.1 q hq).1, ((key k hk).2.1 q hq).2⟩
  refine ⟨⟨hD0, hR1, hR2⟩, ⟨⟨by simp [gflowPattern, OpenGraph.toPattern],
    by simp [gflowPattern, OpenGraph.toPattern], fun c _ => by simp [gflowPattern,
      OpenGraph.toPattern]⟩, ⟨hD0, fun k hk q hq => ((key k hk).2.1 q hq).1,
    fun k hk hnone q hq => ?_, fun i _ => by rw [hmeas, List.mem_toFinset]; exact hord.2.1 i⟩,
    fun k hk q hq => (key k hk).2.2 q hq⟩⟩
  rcases ((key k hk).2.1 q hq).2 with h | h | h
  · exact absurd hnone h
  · exact Or.inl h
  · exact Or.inr (Finset.mem_union_right _ h)

end

end QCertBench.GFLOW
