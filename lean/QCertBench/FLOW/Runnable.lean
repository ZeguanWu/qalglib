import QCertBench.FLOW.Branch

/-!
# FLOW: DK06's pattern is runnable and valid

"By conditions (F1) and (F2) the obtained pattern is runnable, since the product can always be
ordered according to `>`" (DK06 p. 3). Every command of `N_{I^c}`, `E_G` and the factors of the
qubits of the product order is checked at its position: the corrections of `i` act on `f(i)` and on
the neighbours `k ≠ i` of `f(i)`, which are after `i` by (F1) and (F2), so not yet measured.
-/

namespace QCertBench.FLOW

open QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.PATTERNSEM

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Splitting lists -/

omit [Fintype V] [DecidableEq V] in
lemma split_append {α : Type*} {l₁ l₂ X Y : List α} {c : α} (h : l₁ ++ c :: l₂ = X ++ Y) :
    (∃ v, X = l₁ ++ c :: v) ∨ (∃ u, l₁ = X ++ u ∧ Y = u ++ c :: l₂) := by
  rcases List.append_eq_append_iff.1 h with ⟨a', hX, hc⟩ | ⟨c', hl, hY⟩
  · cases a' with
    | nil =>
      right
      refine ⟨[], by simp [hX], ?_⟩
      simpa using hc.symm
    | cons d a'' =>
      left
      simp only [List.cons_append, List.cons.injEq] at hc
      exact ⟨a'', by rw [hX, hc.1]⟩
  · exact Or.inr ⟨c', hl, hY⟩

omit [Fintype V] [DecidableEq V] in
lemma split_flatMap {α β : Type*} (g : α → List β) {l₂ : List β} {c : β} :
    ∀ (L : List α) (l₁ : List β), l₁ ++ c :: l₂ = L.flatMap g →
      ∃ pre i post u v, L = pre ++ i :: post ∧ g i = u ++ c :: v ∧ l₁ = pre.flatMap g ++ u
  | [], l₁, h => by simp at h
  | i :: L, l₁, h => by
    rw [List.flatMap_cons] at h
    rcases split_append h with ⟨v, hv⟩ | ⟨u, hu, hL⟩
    · exact ⟨[], i, L, l₁, v, rfl, hv, by simp⟩
    · obtain ⟨pre, j, post, u', v', hL', hg, hu'⟩ := split_flatMap g L u hL.symm
      exact ⟨i :: pre, j, post, u', v', by rw [hL', List.cons_append], hg,
        by rw [hu, hu', List.flatMap_cons, List.append_assoc]⟩

omit [Fintype V] [DecidableEq V] in
lemma getElem_split {α : Type*} (l : List α) (k : ℕ) (hk : k < l.length) :
    l = l.take k ++ l[k] :: l.drop (k + 1) := by
  rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]

/-! ### Measured and prepared qubits -/

omit [Fintype V] in
lemma measuredIn_append (l₁ l₂ : List (Cmd V)) :
    measuredIn (l₁ ++ l₂) = measuredIn l₁ ∪ measuredIn l₂ := by
  simp [measuredIn, List.filterMap_append, List.toFinset_append]

omit [Fintype V] in
lemma preparedIn_append (l₁ l₂ : List (Cmd V)) :
    preparedIn (l₁ ++ l₂) = preparedIn l₁ ∪ preparedIn l₂ := by
  simp [preparedIn, List.filterMap_append, List.toFinset_append]

omit [Fintype V] in
lemma measuredIn_eq_empty {l : List (Cmd V)} (h : ∀ c ∈ l, c.measOf = none) : measuredIn l = ∅ := by
  simp [measuredIn, List.filterMap_eq_nil_iff.2 h]

omit [Fintype V] in
lemma preparedIn_eq_empty {l : List (Cmd V)} (h : ∀ c ∈ l, c.prepOf = none) :
    preparedIn l = ∅ := by
  simp [preparedIn, List.filterMap_eq_nil_iff.2 h]

lemma mem_prepCmds {og : OpenGraph V} {c : Cmd V} (hc : c ∈ og.prepCmds) :
    ∃ a, a ∉ og.I ∧ c = Cmd.N a := by
  simp only [OpenGraph.prepCmds, List.mem_map, Finset.mem_toList, Finset.mem_compl] at hc
  obtain ⟨a, ha, rfl⟩ := hc
  exact ⟨a, ha, rfl⟩

lemma mem_entCmds {og : OpenGraph V} [DecidableRel og.G.Adj] {c : Cmd V} (hc : c ∈ og.entCmds) :
    ∃ a b h, c = Cmd.E a b h := by
  simp only [OpenGraph.entCmds, List.mem_map] at hc
  obtain ⟨p, _, rfl⟩ := hc
  exact ⟨_, _, _, rfl⟩

lemma measuredIn_prep_ent (og : OpenGraph V) [DecidableRel og.G.Adj] :
    measuredIn (og.prepCmds ++ og.entCmds) = ∅ := by
  refine measuredIn_eq_empty fun c hc => ?_
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨a, _, rfl⟩ := mem_prepCmds hc
    rfl
  · obtain ⟨a, b, h, rfl⟩ := mem_entCmds hc
    rfl

lemma mem_preparedIn_prep (og : OpenGraph V) {a : V} (ha : a ∉ og.I) :
    a ∈ preparedIn og.prepCmds :=
  mem_preparedIn_iff.2 (by simp [OpenGraph.prepCmds, ha])

lemma preparedIn_prep_ent (og : OpenGraph V) [DecidableRel og.G.Adj] (a : V) :
    a ∈ preparedIn (og.prepCmds ++ og.entCmds) ↔ a ∉ og.I := by
  rw [preparedIn_append, Finset.mem_union, mem_preparedIn_iff, mem_preparedIn_iff]
  constructor
  · rintro (h | h)
    · obtain ⟨b, hb, hab⟩ := mem_prepCmds h
      cases hab
      exact hb
    · obtain ⟨_, _, _, h⟩ := mem_entCmds h
      cases h
  · intro ha
    exact Or.inl (by simp [OpenGraph.prepCmds, ha])

lemma measuredIn_qubitCmds (og : OpenGraph V) [DecidableRel og.G.Adj] (f : V → V) (α : V → ℝ)
    (i : V) : measuredIn (qubitCmds og f α i) = {i} := by
  rw [qubitCmds, show (Cmd.M i .XY (α i) Signal.zero Signal.zero ::
      ((((og.G.neighborFinset (f i)).erase i).toList.map fun k => Cmd.Z k (Signal.out i)) ++
        [Cmd.X (f i) (Signal.out i)])) =
      [Cmd.M i .XY (α i) Signal.zero Signal.zero] ++
        ((((og.G.neighborFinset (f i)).erase i).toList.map fun k => Cmd.Z k (Signal.out i)) ++
          [Cmd.X (f i) (Signal.out i)]) from rfl, measuredIn_append,
    measuredIn_eq_empty (l := _ ++ _) fun c hc => by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hc
      rcases hc with ⟨k, _, rfl⟩ | rfl <;> rfl]
  simp [measuredIn, Cmd.measOf]

lemma preparedIn_qubitCmds (og : OpenGraph V) [DecidableRel og.G.Adj] (f : V → V) (α : V → ℝ)
    (i : V) : preparedIn (qubitCmds og f α i) = ∅ := by
  refine preparedIn_eq_empty fun c hc => ?_
  simp only [qubitCmds, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | ⟨k, _, rfl⟩ | rfl <;> rfl

lemma measuredIn_blocks (og : OpenGraph V) [DecidableRel og.G.Adj] (f : V → V) (α : V → ℝ) :
    ∀ L : List V, measuredIn (L.flatMap (qubitCmds og f α)) = L.toFinset
  | [] => by simp [measuredIn]
  | i :: L => by
    rw [List.flatMap_cons, measuredIn_append, measuredIn_qubitCmds, measuredIn_blocks og f α L]
    simp

lemma preparedIn_blocks (og : OpenGraph V) [DecidableRel og.G.Adj] (f : V → V) (α : V → ℝ) :
    ∀ L : List V, preparedIn (L.flatMap (qubitCmds og f α)) = ∅
  | [] => by simp [preparedIn]
  | i :: L => by
    rw [List.flatMap_cons, preparedIn_append, preparedIn_qubitCmds, preparedIn_blocks og f α L]
    simp

/-- A command of the factor of `i`, with the commands before it in the factor: either the
measurement first, or a correction after it. -/
lemma qubitCmds_split (og : OpenGraph V) [DecidableRel og.G.Adj] (f : V → V) (α : V → ℝ) (i : V)
    {u v : List (Cmd V)} {c : Cmd V} (h : qubitCmds og f α i = u ++ c :: v) :
    (u = [] ∧ c = Cmd.M i .XY (α i) Signal.zero Signal.zero) ∨
      (measuredIn u = {i} ∧
        ((∃ k ∈ (og.G.neighborFinset (f i)).erase i, c = Cmd.Z k (Signal.out i)) ∨
          c = Cmd.X (f i) (Signal.out i))) := by
  cases u with
  | nil =>
    simp only [qubitCmds, List.nil_append, List.cons.injEq] at h
    exact Or.inl ⟨rfl, h.1.symm⟩
  | cons d u' =>
    simp only [qubitCmds, List.cons_append, List.cons.injEq] at h
    obtain ⟨hd, hrest⟩ := h
    have hmem : ∀ x ∈ u' ++ c :: v, (∃ k ∈ (og.G.neighborFinset (f i)).erase i,
        x = Cmd.Z k (Signal.out i)) ∨ x = Cmd.X (f i) (Signal.out i) := by
      intro x hx
      rw [← hrest] at hx
      simp only [List.mem_append, List.mem_map, Finset.mem_toList, List.mem_singleton] at hx
      rcases hx with ⟨k, hk, rfl⟩ | rfl
      · exact Or.inl ⟨k, hk, rfl⟩
      · exact Or.inr rfl
    refine Or.inr ⟨?_, hmem c (by simp)⟩
    rw [show d :: u' = [d] ++ u' from rfl, measuredIn_append, ← hd,
      measuredIn_eq_empty (l := u') fun x hx => ?_]
    · simp [measuredIn, Cmd.measOf]
    · rcases hmem x (List.mem_append_left _ hx) with ⟨k, _, rfl⟩ | rfl <;> rfl

/-! ### Each command at its position -/

/-- **The commands of DK06's pattern, one by one**: for a command `c` with the commands `l₁` before
it, its signals are measured, its qubits are not measured and are inputs or prepared (or it is a
preparation), and a preparation is fresh. -/
theorem flowPattern_split (og : OpenGraph V) [DecidableRel og.G.Adj] {f : V → V}
    {gt : V → V → Prop} {ord : List V} (α : V → ℝ) (hflow : IsFlow og f gt)
    (hord : IsMeasOrder og gt ord) (l₁ l₂ : List (Cmd V)) (c : Cmd V)
    (h : (flowPattern og f ord α).cmds = l₁ ++ c :: l₂) :
    c.dom ⊆ measuredIn l₁ ∧
      (∀ q ∈ c.qubits, q ∉ measuredIn l₁ ∧ (c.prepOf ≠ none ∨ q ∈ og.I ∨ q ∈ preparedIn l₁)) ∧
      (∀ q ∈ c.prepOf, q ∉ og.I ∧ q ∉ preparedIn l₁) := by
  change og.prepCmds ++ og.entCmds ++ ord.flatMap (qubitCmds og f α) = l₁ ++ c :: l₂ at h
  rcases split_append h.symm with ⟨v, hv⟩ | ⟨u, hu, hrest⟩
  · -- `c` is in `N_{I^c}` or `E_G`
    have hm : measuredIn l₁ = ∅ := by
      have := measuredIn_prep_ent og
      rw [hv, measuredIn_append] at this
      exact Finset.union_eq_empty.1 this |>.1
    rcases split_append hv.symm with ⟨v', hv'⟩ | ⟨u, hu, hent⟩
    · -- a preparation `N_a`
      obtain ⟨a, ha, rfl⟩ := mem_prepCmds (show c ∈ og.prepCmds by rw [hv']; simp)
      refine ⟨by simp [Cmd.dom], fun q hq => ⟨by simp [hm], Or.inl (by simp [Cmd.prepOf])⟩,
        fun q hq => ?_⟩
      simp only [Cmd.prepOf, Option.mem_def, Option.some.injEq] at hq
      subst hq
      refine ⟨ha, fun hq => ?_⟩
      have hnd : og.prepCmds.Nodup :=
        (Finset.nodup_toList _).map fun _ _ h => Cmd.N.inj h
      rw [hv'] at hnd
      exact (List.nodup_append.1 hnd).2.2 _ (mem_preparedIn_iff.1 hq) _ List.mem_cons_self rfl
    · -- an entangling command `E_ab`
      obtain ⟨a, b, hab, rfl⟩ := mem_entCmds (show c ∈ og.entCmds by rw [hent]; simp)
      refine ⟨by simp [Cmd.dom], fun q _ => ⟨by simp [hm], ?_⟩, fun q hq => by
        simp [Cmd.prepOf] at hq⟩
      by_cases hqI : q ∈ og.I
      · exact Or.inr (Or.inl hqI)
      · refine Or.inr (Or.inr ?_)
        rw [hu, preparedIn_append]
        exact Finset.mem_union_left _ (mem_preparedIn_prep og hqI)
  · -- `c` is in the factor of a qubit `i` of the order
    obtain ⟨pre, i, post, u', v', hord', hg, hu'⟩ := split_flatMap _ ord u hrest.symm
    obtain ⟨hnd, hmem, hpw⟩ := hord
    rw [hord'] at hnd hpw
    have hiO : i ∉ og.O := (hmem i).1 (by rw [hord']; simp)
    obtain ⟨hfI, hadj, hF1, hF2⟩ := hflow.2 i hiO
    have hipre : i ∉ pre := fun hp =>
      (List.disjoint_of_nodup_append hnd) hp List.mem_cons_self
    have hbefore : ∀ a ∈ pre, ¬ gt a i := fun a ha =>
      (List.pairwise_append.1 hpw).2.2 a ha i List.mem_cons_self
    have hm : measuredIn l₁ = pre.toFinset ∪ measuredIn u' := by
      rw [hu, hu', measuredIn_append, measuredIn_prep_ent, measuredIn_append, measuredIn_blocks,
        Finset.empty_union]
    have hprep : ∀ q, q ∉ og.I → q ∈ preparedIn l₁ := fun q hq => by
      rw [hu, preparedIn_append]
      exact Finset.mem_union_left _ ((preparedIn_prep_ent og q).2 hq)
    have hqubit : ∀ q, q ∈ og.I ∨ q ∈ preparedIn l₁ := fun q => by
      by_cases hq : q ∈ og.I
      · exact Or.inl hq
      · exact Or.inr (hprep q hq)
    have hlater : ∀ a, gt a i → a ∉ pre ∧ a ≠ i := fun a ha =>
      ⟨fun hap => hbefore a hap ha, fun hai => by subst hai; exact hflow.1.irrefl a ha⟩
    rcases qubitCmds_split og f α i hg with ⟨hu0, rfl⟩ | ⟨hmu, hc⟩
    · -- the measurement `M_i`
      subst hu0
      refine ⟨by simp [Cmd.dom, Signal.zero], fun q hq => ⟨?_, Or.inr (hqubit q)⟩,
        fun q hq => by simp [Cmd.prepOf] at hq⟩
      simp only [Cmd.qubits, Finset.mem_singleton] at hq
      subst hq
      rw [hm]
      simp [measuredIn, hipre]
    · -- a correction `Z_k^{s_i}` or `X_{f(i)}^{s_i}`
      have hdom : ∀ (j : V), (Signal.out i : Signal V).dom ⊆ measuredIn l₁ := fun _ => by
        simp [Signal.out, hm, hmu]
      rcases hc with ⟨k, hk, rfl⟩ | rfl
      · rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hk
        obtain ⟨hkp, hki⟩ := hlater k (hF2 k hk.2 hk.1)
        refine ⟨hdom k, fun q hq => ⟨?_, Or.inr (hqubit q)⟩, fun q hq => by
          simp [Cmd.prepOf] at hq⟩
        simp only [Cmd.qubits, Finset.mem_singleton] at hq
        subst hq
        simp [hm, hmu, hkp, hki]
      · obtain ⟨hfp, hfi⟩ := hlater (f i) hF1
        refine ⟨hdom (f i), fun q hq => ⟨?_, Or.inr (hqubit q)⟩, fun q hq => by
          simp [Cmd.prepOf] at hq⟩
        simp only [Cmd.qubits, Finset.mem_singleton] at hq
        subst hq
        simp [hm, hmu, hfp, hfi]

/-- **The claim `FlowRunnable`**: DK06's pattern is runnable ((R0)–(R2)) and valid. -/
theorem flowRunnable_of (og : OpenGraph V) [DecidableRel og.G.Adj] {f : V → V}
    {gt : V → V → Prop} {ord : List V} (α : V → ℝ) (hflow : IsFlow og f gt)
    (hord : IsMeasOrder og gt ord) :
    (flowPattern og f ord α).Runnable ∧ (flowPattern og f ord α).Valid := by
  have key := fun k (hk : k < (flowPattern og f ord α).cmds.length) =>
    flowPattern_split og α hflow hord _ _ _ (getElem_split _ k hk)
  have hmeas : measuredIn (flowPattern og f ord α).cmds = ord.toFinset := by
    show measuredIn (og.prepCmds ++ og.entCmds ++ ord.flatMap (qubitCmds og f α)) = _
    rw [measuredIn_append, measuredIn_prep_ent, measuredIn_blocks, Finset.empty_union]
  have hprep : ∀ a, a ∈ preparedIn (flowPattern og f ord α).cmds ↔ a ∉ og.I := by
    intro a
    show a ∈ preparedIn (og.prepCmds ++ og.entCmds ++ ord.flatMap (qubitCmds og f α)) ↔ _
    rw [preparedIn_append, preparedIn_blocks, Finset.union_empty, preparedIn_prep_ent]
  have hR2 : (flowPattern og f ord α).R2 := fun i _ =>
    ⟨by rw [hmeas, List.mem_toFinset]; exact hord.2.1 i, hprep i⟩
  have hD0 : (flowPattern og f ord α).D0 := fun k hk => (key k hk).1
  have hR1 : (flowPattern og f ord α).R1 := fun k hk q hq =>
    ⟨((key k hk).2.1 q hq).1, ((key k hk).2.1 q hq).2⟩
  refine ⟨⟨hD0, hR1, hR2⟩, ⟨⟨by simp [flowPattern, OpenGraph.toPattern],
    by simp [flowPattern, OpenGraph.toPattern], fun c _ => by simp [flowPattern,
      OpenGraph.toPattern]⟩, ⟨hD0, fun k hk q hq => ((key k hk).2.1 q hq).1,
    fun k hk hnone q hq => ?_, fun i _ => by rw [hmeas, List.mem_toFinset]; exact hord.2.1 i⟩,
    fun k hk q hq => (key k hk).2.2 q hq⟩⟩
  rcases ((key k hk).2.1 q hq).2 with h | h | h
  · exact absurd hnone h
  · exact Or.inl h
  · exact Or.inr (Finset.mem_union_right _ h)

end

end QCertBench.FLOW
