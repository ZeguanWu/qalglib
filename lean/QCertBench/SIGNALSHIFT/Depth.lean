import QCertBench.SIGNALSHIFT.Basic
import QCertBench.SIGNALSHIFT.Statement

/-!
# SIGNALSHIFT: BK09 Theorem 5.1 (proof of `DepthMonotone`)

BK09's proof (pp. 10–11): shifting `S_i^t` removes the arcs `t_j → i` and adds arcs `t_j → a_k` for
the commands `a_k` that depend on `i`; a path through a new arc `t_j → a_k` is matched by the path
through `t_j → i → a_k` of the old digraph. In general:

* every arc of the signal-shifted digraph is a path of the original one (`listArc_shiftList`;
  cancellations in `ℤ₂` only remove arcs);
* the arcs of a definite pattern go from a qubit measured earlier to a command later, so along a
  path the position of the measurement increases (`arc_lt`) and a chain of arcs is a path
  (`nodup_of_chain`);
* so each path of the shifted digraph gives a path of the original with at least as many vertices
  (`expand_path`), and the depth does not increase (`qdepth_signalShift_le`).
-/

namespace QCertBench.SIGNALSHIFT

open QCertBench.PATTERN QCertBench.STANDARD

universe u

variable {Q : Type*} [DecidableEq Q]

/-! ## The arcs of a command list -/

/-- The arcs of the execution digraph of a command list (BK09 Definition 3.2). -/
def listArc (l : List (Cmd Q)) (a j : Q) : Prop :=
  ∃ c ∈ l, cmdTarget c = some j ∧ a ∈ c.dom

lemma listArc_cons {c : Cmd Q} {l : List (Cmd Q)} {a j : Q} :
    listArc (c :: l) a j ↔ (cmdTarget c = some j ∧ a ∈ c.dom) ∨ listArc l a j := by
  simp [listArc]

lemma target_shiftCmd (i : Q) (t : Signal Q) (c : Cmd Q) :
    cmdTarget (shiftCmd i t c) = cmdTarget c := by
  rw [← target_skel, skel_shiftCmd, target_skel]

lemma listArc_map_shift {i : Q} {t : Signal Q} {l : List (Cmd Q)} {a j : Q}
    (h : listArc (l.map (shiftCmd i t)) a j) : listArc l a j ∨ (a ∈ t.dom ∧ listArc l i j) := by
  obtain ⟨c', hc', ht, ha⟩ := h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
  rw [target_shiftCmd] at ht
  rcases dom_shiftCmd ha with h | ⟨h1, h2⟩
  · exact Or.inl ⟨c, hc, ht, h⟩
  · exact Or.inr ⟨h1, c, hc, ht, h2⟩

lemma transGen_of_forall {α : Type*} {r p : α → α → Prop} (h : ∀ a b, r a b → Relation.TransGen p a b)
    {a b : α} (hab : Relation.TransGen r a b) : Relation.TransGen p a b := by
  induction hab with
  | single h1 => exact h _ _ h1
  | tail _ h2 ih => exact ih.trans (h _ _ h2)

/-- **Every arc of the signal-shifted digraph is a path of the original digraph.** -/
theorem listArc_shiftList : ∀ (l : List (Cmd Q)) (a j : Q),
    listArc (shiftList l) a j → Relation.TransGen (listArc l) a j
  | [], a, j, h => by
    rw [shiftList_nil] at h
    obtain ⟨c, hc, -⟩ := h
    simp at hc
  | c :: l, a, j, h => by
    by_cases hc : IsXYMeas c
    · obtain ⟨i, α, s, t, rfl⟩ := hc
      rw [shiftList_cons_M, listArc_cons] at h
      rcases h with ⟨ht, ha⟩ | h
      · refine .single (listArc_cons.2 (Or.inl ⟨ht, ?_⟩))
        simp only [Cmd.dom, Signal.zero, Finset.union_empty] at ha
        exact Finset.mem_union_left _ ha
      · refine transGen_of_forall (fun x y hxy => ?_) (listArc_shiftList (l.map (shiftCmd i t)) a j h)
        rcases listArc_map_shift hxy with h1 | ⟨h1, h2⟩
        · exact .single (listArc_cons.2 (Or.inr h1))
        · exact .tail (.single (listArc_cons.2 (Or.inl ⟨rfl, Finset.mem_union_right _ h1⟩)))
            (listArc_cons.2 (Or.inr h2))
    · rw [shiftList_cons_of_not c l hc, listArc_cons] at h
      rcases h with h | h
      · exact .single (listArc_cons.2 (Or.inl h))
      · exact transGen_of_forall (fun x y hxy => .single (listArc_cons.2 (Or.inr hxy)))
          (listArc_shiftList l a j h)
  termination_by l => l.length
  decreasing_by all_goals simp

/-! ## The arcs of a definite pattern go forward -/

/-- The position of the first measurement of `a` in the list (its length if there is none). -/
def mpos (l : List (Cmd Q)) (a : Q) : ℕ :=
  l.findIdx fun c => decide (c.measOf = some a)

lemma mem_qubits_of_target {c : Cmd Q} {j : Q} (h : cmdTarget c = some j) : j ∈ c.qubits := by
  cases c <;> simp_all [cmdTarget, Cmd.qubits]

/-- **An arc of a definite pattern** goes from a qubit measured before the command to a qubit not
measured before it, so the position of the first measurement increases strictly. -/
theorem arc_lt (P : Pattern Q) (hD : P.Definite) {a j : Q} (h : ExecArc P a j) :
    mpos P.cmds a < mpos P.cmds j := by
  obtain ⟨c, hc, ht, ha⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  have hka : a ∈ measuredIn (P.cmds.take k) := hD.1 k hk ha
  obtain ⟨k', hk', hm⟩ := Pattern.mem_measuredIn.1 hka
  rw [List.getElem_take] at hm
  have hk'k : k' < k := by
    have := List.length_take_le k P.cmds
    simp only [List.length_take] at hk'
    omega
  have h1 : mpos P.cmds a ≤ k' := by
    by_contra hlt
    have := List.not_of_lt_findIdx (p := fun c : Cmd Q => decide (c.measOf = some a)) (not_le.1 hlt)
    simp [hm] at this
  have h2 : k ≤ mpos P.cmds j := by
    by_contra hlt
    replace hlt := not_le.1 hlt
    have hlen : P.cmds.findIdx (fun c => decide (c.measOf = some j)) < P.cmds.length :=
      lt_of_lt_of_le hlt hk.le
    have hp := List.findIdx_getElem (w := hlen)
    simp only [decide_eq_true_eq] at hp
    have hmem : j ∈ measuredIn (P.cmds.take k) := Pattern.mem_measuredIn.2
      ⟨_, by simp only [List.length_take]; exact lt_min hlt hlen, by rw [List.getElem_take]; exact hp⟩
    exact hD.2.1 k hk j (mem_qubits_of_target ht) hmem
  omega

/-- The endpoints of the arcs of a pattern on its space are qubits of `V`. -/
lemma arc_mem (P : Pattern Q) (hP : P.Valid) {a j : Q} (h : ExecArc P a j) : a ∈ P.V ∧ j ∈ P.V := by
  obtain ⟨c, hc, ht, ha⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  refine ⟨P.measuredIn_subset hP.1 (P.measuredIn_take_subset k (hP.2.1.1 k hk ha)), ?_⟩
  exact hP.1.2.2 _ (List.getElem_mem hk) (mem_qubits_of_target ht)

/-! ## Paths -/

omit [DecidableEq Q] in
/-- A path through an arc of the transitive closure becomes a longer chain of arcs. -/
lemma extend_chain {R : Q → Q → Prop} {V : Finset Q} (hV : ∀ x y, R x y → x ∈ V ∧ y ∈ V)
    {a b : Q} (hab : Relation.TransGen R a b) (m : List Q) (hm : (b :: m).IsChain R)
    (hmV : ∀ v ∈ b :: m, v ∈ V) :
    ∃ m' : List Q, (a :: m').IsChain R ∧ m.length + 1 ≤ m'.length ∧ ∀ v ∈ a :: m', v ∈ V := by
  induction hab using Relation.TransGen.head_induction_on with
  | single h =>
    refine ⟨b :: m, List.IsChain.cons_cons h hm, by simp, fun v hv => ?_⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact (hV _ _ h).1
    · exact hmV v hv
  | head h' _ hc =>
    obtain ⟨m', hm', hlen, hV'⟩ := hc
    refine ⟨_ :: m', List.IsChain.cons_cons h' hm', by simp; omega, fun v hv => ?_⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact (hV _ _ h').1
    · exact hV' v hv

omit [DecidableEq Q] in
/-- **A chain of arcs of the transitive closure gives a chain of arcs at least as long.** -/
lemma expand_path {R R' : Q → Q → Prop} {V : Finset Q} (hV : ∀ x y, R x y → x ∈ V ∧ y ∈ V)
    (hR : ∀ x y, R' x y → Relation.TransGen R x y) :
    ∀ π : List Q, π.IsChain R' → (∀ v ∈ π, v ∈ V) → π ≠ [] →
      ∃ π' : List Q, π'.head? = π.head? ∧ π'.IsChain R ∧ π.length ≤ π'.length ∧ ∀ v ∈ π', v ∈ V
  | [], _, _, h => absurd rfl h
  | [a], _, hπ, _ => ⟨[a], rfl, List.IsChain.singleton a, le_rfl, hπ⟩
  | a :: b :: rest, hc, hπ, _ => by
    have hc' := List.isChain_cons_cons.1 hc
    obtain ⟨π', hhead, hch, hlen, hV'⟩ := expand_path hV hR (b :: rest) hc'.2
      (fun v hv => hπ v (List.mem_cons_of_mem _ hv)) (by simp)
    obtain ⟨m, rfl⟩ : ∃ m, π' = b :: m := by
      cases π' with
      | nil => simp at hhead
      | cons x m =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        exact ⟨m, by rw [hhead]⟩
    obtain ⟨m', hm', hlen', hV''⟩ := extend_chain hV (hR a b hc'.1) m hch hV'
    exact ⟨a :: m', rfl, hm', by simp only [List.length_cons] at hlen ⊢; omega, hV''⟩

omit [DecidableEq Q] in
/-- Along a chain of a relation that increases a potential in `ℕ`, no vertex repeats. -/
lemma nodup_of_chain {R : Q → Q → Prop} (f : Q → ℕ) (hf : ∀ x y, R x y → f x < f y)
    {π : List Q} (hπ : π.IsChain R) : π.Nodup := by
  have hm : (π.map f).IsChain (· < ·) := List.isChain_map_of_isChain f hf hπ
  have hs : (π.map f).Pairwise (· < ·) := List.isChain_iff_pairwise.1 hm
  exact List.Nodup.of_map f (hs.imp ne_of_lt)

/-! ## The depth -/

lemma path_length_le (P : Pattern Q) {π : List Q} (hπ : IsPath P π) : π.length ≤ P.V.card := by
  obtain ⟨-, hnd, hV, -⟩ := hπ
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card fun v hv => hV v (List.mem_toFinset.1 hv)

lemma le_qdepth (P : Pattern Q) {π : List Q} (hπ : IsPath P π) : π.length ≤ qdepth P :=
  le_csSup ⟨P.V.card, by rintro n ⟨π, hπ, rfl⟩; exact path_length_le P hπ⟩ ⟨π, hπ, rfl⟩

/-- **BK09 Theorem 5.1**: signal shifting does not increase the quantum computation depth of a
valid pattern. -/
theorem qdepth_signalShift_le (P : Pattern Q) (hP : P.Valid) : qdepth (signalShift P) ≤ qdepth P := by
  apply csSup_le'
  rintro n ⟨π, ⟨hne, -, hV, hch⟩, rfl⟩
  have hR : ∀ x y, ExecArc (signalShift P) x y → Relation.TransGen (ExecArc P) x y :=
    listArc_shiftList P.cmds
  obtain ⟨π', -, hch', hlen, hV'⟩ :=
    expand_path (fun x y h => arc_mem P hP h) hR π hch hV hne
  have hnd' := nodup_of_chain (mpos P.cmds) (fun x y h => arc_lt P hP.2.1 h) hch'
  have hne' : π' ≠ [] := by
    rintro rfl
    exact hne (List.eq_nil_of_length_eq_zero (by simpa using hlen))
  exact hlen.trans (le_qdepth P ⟨hne', hnd', hV', hch'⟩)

/-- **The claim `DepthMonotone`.** -/
theorem depthMonotone : DepthMonotone.{u} :=
  fun _ _ P hP _ _ => qdepth_signalShift_le P hP

end QCertBench.SIGNALSHIFT
