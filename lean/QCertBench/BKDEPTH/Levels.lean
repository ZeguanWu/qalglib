import QCertBench.BKDEPTH.Inv
import QCertBench.SIGNALSHIFT.Depth

/-!
# BKDEPTH: the levels of a cut into standard parts (for Theorem 4.1)

For a valid command list cut into consecutive parts in `EMC` form, `levels` builds a level function
`H` with the invariant of `Inv.lean` and values `1, …, N` on the computation space, where `N` is the
sum of the parts' quantum depths. This is BK09's "the sum of the depths of its standard parts" (proof
of Theorem 4.1, p. 9):
* the levels of the first part are the vertex counts of its longest paths ending at each qubit
  (`hlev`, at most the part's depth);
* the qubits it does not measure get the levels of the rest, shifted up by the part's depth.

Validity is used relative to the qubits `M₀` measured before the current part (`RelValid`), as
(D0), (D1) and `OnSpace` say it for the whole list:
* commands depend on qubits of `M₀` or measured earlier in the part;
* commands act on qubits of `V` that are neither in `M₀` nor measured earlier.

Along an arc, the position of the first measurement increases (`pot`), so a longest path can be
extended by an arc (`hlev_lt`). In a part in `EMC` form no `X` comes before an `E`
(`emc_no_xe`).
-/

namespace QCertBench.BKDEPTH

open QCertBench.PATTERN QCertBench.STANDARD QCertBench.SIGNALSHIFT

variable {Q : Type*} [DecidableEq Q]

/-- **Validity relative to the qubits `M₀` measured before**: every command depends only on qubits
of `M₀` or measured earlier in `l`, and acts on qubits of `V` that are neither. -/
def RelValid (V M₀ : Finset Q) (l : List (Cmd Q)) : Prop :=
  ∀ k (hk : k < l.length), l[k].dom ⊆ M₀ ∪ measuredIn (l.take k) ∧
    ∀ i ∈ l[k].qubits, i ∈ V ∧ i ∉ M₀ ∪ measuredIn (l.take k)

lemma measuredIn_append' (l₁ l₂ : List (Cmd Q)) :
    measuredIn (l₁ ++ l₂) = measuredIn l₁ ∪ measuredIn l₂ := by
  simp [measuredIn, List.filterMap_append, List.toFinset_append]

lemma relValid_of_valid (P : Pattern Q) (hP : P.Valid) : RelValid P.V ∅ P.cmds := by
  intro k hk
  refine ⟨fun x hx => Finset.mem_union_right _ (hP.2.1.1 k hk hx),
    fun i hi => ⟨hP.1.2.2 _ (List.getElem_mem hk) hi, fun h => ?_⟩⟩
  rw [Finset.empty_union] at h
  exact hP.2.1.2.1 k hk i hi h

lemma relValid_left {V M₀ : Finset Q} {s r : List (Cmd Q)} (h : RelValid V M₀ (s ++ r)) :
    RelValid V M₀ s := by
  intro k hk
  have hk' : k < (s ++ r).length := by simp; omega
  have h1 := h k hk'
  rw [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at h1
  exact h1

lemma relValid_right {V M₀ : Finset Q} {s r : List (Cmd Q)} (h : RelValid V M₀ (s ++ r)) :
    RelValid V (M₀ ∪ measuredIn s) r := by
  intro k hk
  have hk' : s.length + k < (s ++ r).length := by simp; omega
  have h1 := h (s.length + k) hk'
  rw [List.getElem_append_right (by omega), List.take_append, measuredIn_append'] at h1
  simp only [Nat.add_sub_cancel_left] at h1
  rw [List.take_of_length_le (by omega : s.length ≤ s.length + k)] at h1
  simpa [Finset.union_assoc] using h1

lemma measuredIn_subset_V {V M₀ : Finset Q} {l : List (Cmd Q)} (h : RelValid V M₀ l) :
    measuredIn l ⊆ V := by
  intro i hi
  obtain ⟨k, hk, hm⟩ := Pattern.mem_measuredIn.1 hi
  exact ((h k hk).2 i (Cmd.mem_qubits_of_measOf hm)).1

/-! ## Arcs of a part -/

/-- The potential: `0` on `M₀`, one more than the position of the first measurement elsewhere. -/
def pot (M₀ : Finset Q) (s : List (Cmd Q)) (v : Q) : ℕ :=
  if v ∈ M₀ then 0 else mpos s v + 1

/-- **An arc of a part** goes from `M₀` or from a qubit measured earlier, to a qubit of `V` outside
`M₀`, and raises the potential. -/
lemma arc_facts {V M₀ : Finset Q} {s : List (Cmd Q)} (hR : RelValid V M₀ s) {a b : Q}
    (h : listArc s a b) :
    pot M₀ s a < pot M₀ s b ∧ b ∈ V ∧ b ∉ M₀ ∧ (a ∉ M₀ → a ∈ measuredIn s) := by
  obtain ⟨c, hc, ht, ha⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨hd, hq⟩ := hR k hk
  obtain ⟨hbV, hbn⟩ := hq b (mem_qubits_of_target ht)
  simp only [Finset.mem_union, not_or] at hbn
  have hb : pot M₀ s b = mpos s b + 1 := by simp [pot, hbn.1]
  have h2 : k ≤ mpos s b := by
    by_contra hlt
    replace hlt := not_le.1 hlt
    have hlen : s.findIdx (fun c => decide (c.measOf = some b)) < s.length :=
      lt_of_lt_of_le hlt hk.le
    have hp := List.findIdx_getElem (w := hlen)
    simp only [decide_eq_true_eq] at hp
    exact hbn.2 (Pattern.mem_measuredIn.2
      ⟨_, by simp only [List.length_take]; exact lt_min hlt hlen, by rw [List.getElem_take]; exact hp⟩)
  refine ⟨?_, hbV, hbn.1, fun haM => ?_⟩
  · rw [hb]
    by_cases haM : a ∈ M₀
    · simp [pot, haM]
    · have hka : a ∈ measuredIn (s.take k) := by
        rcases Finset.mem_union.1 (hd ha) with h | h
        · exact absurd h haM
        · exact h
      obtain ⟨k', hk', hm⟩ := Pattern.mem_measuredIn.1 hka
      rw [List.getElem_take] at hm
      have hk'k : k' < k := by
        simp only [List.length_take] at hk'
        omega
      have h1 : mpos s a ≤ k' := by
        by_contra hlt
        have := List.not_of_lt_findIdx (p := fun c : Cmd Q => decide (c.measOf = some a))
          (not_le.1 hlt)
        simp [hm] at this
      simp only [pot, haM, ↓reduceIte]
      omega
  · rcases Finset.mem_union.1 (hd ha) with h | h
    · exact absurd h haM
    · exact Pattern.measuredIn_take_subset (P := ⟨V, ∅, ∅, s⟩) k h

/-! ## The levels of one part -/

/-- **The level of `v` in a part**: the largest number of vertices of a path of the part's
execution digraph ending at `v`. -/
noncomputable def hlev (V : Finset Q) (s : List (Cmd Q)) (v : Q) : ℕ :=
  sSup {k | ∃ π, IsPath (⟨V, ∅, ∅, s⟩ : Pattern Q) π ∧ π.getLast? = some v ∧ π.length = k}

lemma hlev_bdd (V : Finset Q) (s : List (Cmd Q)) (v : Q) :
    BddAbove {k | ∃ π, IsPath (⟨V, ∅, ∅, s⟩ : Pattern Q) π ∧ π.getLast? = some v ∧ π.length = k} :=
  ⟨V.card, by rintro n ⟨π, hπ, -, rfl⟩; exact path_length_le _ hπ⟩

lemma singleton_path {V : Finset Q} {s : List (Cmd Q)} {v : Q} (hv : v ∈ V) :
    IsPath (⟨V, ∅, ∅, s⟩ : Pattern Q) [v] :=
  ⟨by simp, by simp, by simpa using hv, List.IsChain.singleton v⟩

lemma one_le_hlev {V : Finset Q} {s : List (Cmd Q)} {v : Q} (hv : v ∈ V) : 1 ≤ hlev V s v :=
  le_csSup (hlev_bdd V s v) ⟨[v], singleton_path hv, rfl, rfl⟩

lemma hlev_le (V : Finset Q) (s : List (Cmd Q)) (v : Q) :
    hlev V s v ≤ qdepth (⟨V, ∅, ∅, s⟩ : Pattern Q) := by
  by_cases hne : {k | ∃ π, IsPath (⟨V, ∅, ∅, s⟩ : Pattern Q) π ∧ π.getLast? = some v ∧
      π.length = k}.Nonempty
  · exact csSup_le hne (by rintro n ⟨π, hπ, -, rfl⟩; exact le_qdepth _ hπ)
  · rw [hlev, Set.not_nonempty_iff_eq_empty.1 hne, csSup_empty]
    exact Nat.zero_le _

/-- **Along an arc of a part the level increases.** -/
lemma hlev_lt {V M₀ : Finset Q} {s : List (Cmd Q)} (hR : RelValid V M₀ s) {a b : Q}
    (haV : a ∈ V) (h : listArc s a b) : hlev V s a < hlev V s b := by
  obtain ⟨hpot, hbV, -, -⟩ := arc_facts hR h
  obtain ⟨π, hπ, hlast, hlen⟩ := Nat.sSup_mem
    (s := {k | ∃ π, IsPath (⟨V, ∅, ∅, s⟩ : Pattern Q) π ∧ π.getLast? = some a ∧ π.length = k})
    ⟨1, ⟨[a], singleton_path haV, rfl, rfl⟩⟩ (hlev_bdd V s a)
  have hch : (π ++ [b]).IsChain (listArc s) := by
    rw [List.isChain_append]
    refine ⟨hπ.2.2.2, List.IsChain.singleton b, ?_⟩
    intro x hx y hy
    rw [hlast] at hx
    simp only [Option.mem_def, Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx hy
    exact h
  have hpath : IsPath (⟨V, ∅, ∅, s⟩ : Pattern Q) (π ++ [b]) := by
    refine ⟨by simp, nodup_of_chain (pot M₀ s) (fun x y hxy => (arc_facts hR hxy).1) hch, ?_, hch⟩
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact hπ.2.2.1 v hv
    · simp only [List.mem_singleton] at hv
      subst hv
      exact hbV
  have hlen' : hlev V s a = π.length := hlen.symm
  have : hlev V s a + 1 ≤ hlev V s b := by
    rw [hlen']
    refine le_csSup (hlev_bdd V s b) ⟨π ++ [b], hpath, by simp, by simp⟩
  omega

/-! ## Parts in `EMC` form -/

omit [DecidableEq Q] in
/-- In a list in `EMC` form no `X` comes before an `E`. -/
lemma emc_no_xe {l : List (Cmd Q)} (h : EMC l) (i : Q) (s : Signal Q) (u v : Q) (huv : u ≠ v) :
    ¬ [Cmd.X i s, Cmd.E u v huv].Sublist l := by
  obtain ⟨es, ms, cs, rfl, hes, hms, hcs⟩ := h
  intro hsub
  rw [List.append_assoc, pair_sublist_append, pair_sublist_append] at hsub
  rcases hsub with h | ⟨h, -⟩ | h | ⟨h, -⟩ | h
  · exact hes (Cmd.X i s) (h.subset (by simp : Cmd.X i s ∈ [Cmd.X i s, Cmd.E u v huv]))
  · exact hes (Cmd.X i s) h
  · exact hms (Cmd.X i s) (h.subset (by simp : Cmd.X i s ∈ [Cmd.X i s, Cmd.E u v huv]))
  · exact hms (Cmd.X i s) h
  · exact hcs (Cmd.E u v huv) (h.subset (by simp : Cmd.E u v huv ∈ [Cmd.X i s, Cmd.E u v huv]))

/-! ## The levels of a cut -/

/-- **The levels of a cut into standard parts.** -/
theorem levels (V : Finset Q) :
    ∀ (parts : List (List (Cmd Q))) (M₀ : Finset Q), parts ≠ [] → (∀ s ∈ parts, EMC s) →
      RelValid V M₀ parts.flatten →
      ∃ H : Q → ℕ, LevelInv M₀ H parts.flatten ∧
        ∀ v ∈ V, 1 ≤ H v ∧ H v ≤ (parts.map fun s => qdepth (⟨V, ∅, ∅, s⟩ : Pattern Q)).sum
  | [], _, h, _, _ => absurd rfl h
  | [s], M₀, _, hE, hR => by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hR ⊢
    refine ⟨hlev V s, ⟨?_, ?_⟩, fun v hv => ⟨one_le_hlev hv, by simpa using hlev_le V s v⟩⟩
    · intro c hc j hj a ha haM
      have harc : listArc s a j := ⟨c, hc, hj, ha⟩
      exact hlev_lt hR (measuredIn_subset_V hR ((arc_facts hR harc).2.2.2 haM)) harc
    · intro i t u v huv hsub
      exact absurd hsub (emc_no_xe (hE s (by simp)) i t u v huv)
  | s :: r :: rest, M₀, _, hE, hR => by
    simp only [List.flatten_cons] at hR ⊢
    have hRs := relValid_left hR
    have hRr := relValid_right hR
    obtain ⟨Hr, ⟨hA, hX⟩, hB⟩ := levels V (r :: rest) (M₀ ∪ measuredIn s) (by simp)
      (fun t ht => hE t (List.mem_cons_of_mem _ ht)) (by simpa using hRr)
    set qs := qdepth (⟨V, ∅, ∅, s⟩ : Pattern Q)
    let H : Q → ℕ := fun v => if v ∈ measuredIn s then hlev V s v else qs + Hr v
    have hlow : ∀ v ∈ measuredIn s, H v ≤ qs := fun v hv => by
      simp only [H, hv, ↓reduceIte]
      exact hlev_le V s v
    have hhigh : ∀ v ∈ V, v ∉ measuredIn s → qs < H v := fun v hv hvs => by
      simp only [H, hvs, ↓reduceIte]
      have := (hB v hv).1
      omega
    -- the target of a command of `r ++ …` is in `V` and not measured in `s`
    have hrt : ∀ c ∈ (r :: rest).flatten, ∀ j, cmdTarget c = some j →
        j ∈ V ∧ j ∉ M₀ ∪ measuredIn s := by
      intro c hc j hj
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      obtain ⟨hV, hn⟩ := (hRr k (by simpa using hk)).2 j (mem_qubits_of_target hj)
      exact ⟨hV, fun h => hn (Finset.mem_union_left _ h)⟩
    refine ⟨H, ⟨?_, ?_⟩, ?_⟩
    · intro c hc j hj a ha haM
      rcases List.mem_append.1 hc with hc | hc
      · -- a command of the first part
        have harc : listArc s a j := ⟨c, hc, hj, ha⟩
        obtain ⟨-, hjV, -, hams⟩ := arc_facts hRs harc
        have has := hams haM
        by_cases hjs : j ∈ measuredIn s
        · simp only [H, has, hjs, ↓reduceIte]
          exact hlev_lt hRs (measuredIn_subset_V hRs has) harc
        · exact lt_of_le_of_lt (hlow a has) (hhigh j hjV hjs)
      · -- a command of the rest
        obtain ⟨hjV, hjn⟩ := hrt c (by simpa using hc) j hj
        simp only [Finset.mem_union, not_or] at hjn
        by_cases has : a ∈ measuredIn s
        · exact lt_of_le_of_lt (hlow a has) (hhigh j hjV hjn.2)
        · have h1 := hA c (by simpa using hc) j hj a ha (by simp [haM, has])
          simp only [H, has, hjn.2, ↓reduceIte]
          omega
    · intro i t u v huv hsub a ha haM
      rw [pair_sublist_append] at hsub
      -- the other qubit `w` of the `E` lies in a later part
      have hEr : ∀ w, (Cmd.E u v huv ∈ (r :: rest).flatten) → w ∈ ({u, v} : Finset Q) →
          w ∈ V ∧ w ∉ measuredIn s := by
        intro w hE hw
        obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem hE
        have hk'' : (r ++ rest.flatten)[k]'(by simpa using hk) = Cmd.E u v huv := hk'
        have := (hRr k (by simpa using hk)).2 w (by rw [hk'']; simpa [Cmd.qubits] using hw)
        exact ⟨this.1, fun h => this.2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩
      rcases hsub with hsub | ⟨hXs, hEr'⟩ | hsub
      · exact absurd hsub (emc_no_xe (hE s (by simp)) i t u v huv)
      · -- `X` in the first part, `E` in the rest
        obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem hXs
        have hd := (hRs k hk).1 (by rw [hk']; simpa [Cmd.dom] using ha)
        have has : a ∈ measuredIn s := by
          rcases Finset.mem_union.1 hd with h | h
          · exact absurd h haM
          · exact Pattern.measuredIn_take_subset (P := ⟨V, ∅, ∅, s⟩) k h
        have hu := hEr u (by simpa using hEr') (by simp)
        have hv := hEr v (by simpa using hEr') (by simp)
        exact ⟨fun _ => lt_of_le_of_lt (hlow a has) (hhigh v hv.1 hv.2),
          fun _ => lt_of_le_of_lt (hlow a has) (hhigh u hu.1 hu.2)⟩
      · -- both in the rest
        have hEin : Cmd.E u v huv ∈ (r :: rest).flatten := by
          simpa using hsub.subset (by simp : Cmd.E u v huv ∈ [Cmd.X i t, Cmd.E u v huv])
        have hu := hEr u hEin (by simp)
        have hv := hEr v hEin (by simp)
        by_cases has : a ∈ measuredIn s
        · exact ⟨fun _ => lt_of_le_of_lt (hlow a has) (hhigh v hv.1 hv.2),
            fun _ => lt_of_le_of_lt (hlow a has) (hhigh u hu.1 hu.2)⟩
        · obtain ⟨h1, h2⟩ := hX i t u v huv (by simpa using hsub) a ha (by simp [haM, has])
          refine ⟨fun hiu => ?_, fun hiv => ?_⟩
          · have := h1 hiu
            simp only [H, has, hv.2, ↓reduceIte]
            omega
          · have := h2 hiv
            simp only [H, has, hu.2, ↓reduceIte]
            omega
    · intro v hv
      simp only [List.map_cons, List.sum_cons] at hB ⊢
      by_cases hvs : v ∈ measuredIn s
      · simp only [H, hvs, ↓reduceIte]
        exact ⟨one_le_hlev hv, (hlev_le V s v).trans (Nat.le_add_right _ _)⟩
      · simp only [H, hvs, ↓reduceIte]
        have := hB v hv
        omega

end QCertBench.BKDEPTH
