import QCertBench.PATTERN.Statement

/-!
# PATTERN: definiteness, live sets and counts (proofs of `Definiteness`, `LiveSets`, `Counts`)

Everything here is bookkeeping on the command list. The qubits prepared or measured by a list are
the `toFinset` of a `filterMap`; one more command adds the qubit of that command
(`collect_take_succ`). With this, (D0)–(D3) and `PrepFresh` give the live-set step of every command
(`liveStep`), the final live set `O` (`live_length`), and the counts.
-/

namespace QCertBench.PATTERN

open Finset

universe u

/-! ## Qubits collected along a list -/

section Collect

variable {Q : Type u} [DecidableEq Q] {α : Type*} (f : α → Option Q)

lemma mem_collect {l : List α} {i : Q} :
    i ∈ (l.filterMap f).toFinset ↔ ∃ c ∈ l, f c = some i := by
  simp [List.mem_filterMap]

lemma mem_collect_iff_getElem {l : List α} {i : Q} :
    i ∈ (l.filterMap f).toFinset ↔ ∃ k, ∃ hk : k < l.length, f l[k] = some i := by
  rw [mem_collect]
  constructor
  · rintro ⟨c, hc, hci⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    exact ⟨k, hk, hci⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨l[k], List.getElem_mem hk, h⟩

lemma collect_take_succ {l : List α} {k : ℕ} (hk : k < l.length) :
    ((l.take (k + 1)).filterMap f).toFinset =
      ((l.take k).filterMap f).toFinset ∪ (f l[k]).toFinset := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filterMap_append,
    List.toFinset_append]
  congr 1
  cases h : f l[k] <;> simp [h]

lemma collect_take_subset (l : List α) (k : ℕ) :
    ((l.take k).filterMap f).toFinset ⊆ (l.filterMap f).toFinset := by
  intro i hi
  rw [mem_collect] at hi ⊢
  obtain ⟨c, hc, h⟩ := hi
  exact ⟨c, List.mem_of_mem_take hc, h⟩

lemma nodup_collect {l : List α}
    (h : ∀ k (hk : k < l.length), ∀ i ∈ f l[k], i ∉ ((l.take k).filterMap f).toFinset) :
    (l.filterMap f).Nodup := by
  have key : ∀ n, n ≤ l.length → ((l.take n).filterMap f).Nodup := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hn' : n < l.length := hn
      have ih' := ih hn'.le
      rw [List.take_add_one, List.getElem?_eq_getElem hn', List.filterMap_append]
      cases hf : f l[n] with
      | none => simpa [hf] using ih'
      | some i =>
        have hi : i ∉ (l.take n).filterMap f := fun hm => h n hn' i hf (List.mem_toFinset.2 hm)
        simp only [Option.toList_some, List.filterMap_cons, hf, List.filterMap_nil]
        rw [List.nodup_append_comm, List.singleton_append, List.nodup_cons]
        exact ⟨hi, ih'⟩
  have := key l.length le_rfl
  rwa [List.take_of_length_le le_rfl] at this

end Collect

/-! ## Commands -/

namespace Cmd

variable {Q : Type u} [DecidableEq Q]

lemma mem_qubits_of_prepOf {c : Cmd Q} {i : Q} (h : c.prepOf = some i) : i ∈ c.qubits := by
  cases c <;> simp_all [prepOf, qubits]

lemma mem_qubits_of_measOf {c : Cmd Q} {i : Q} (h : c.measOf = some i) : i ∈ c.qubits := by
  cases c <;> simp_all [measOf, qubits]

end Cmd

/-! ## Patterns -/

namespace Pattern

variable {Q : Type u} [DecidableEq Q] (P : Pattern Q)

lemma mem_preparedIn {l : List (Cmd Q)} {i : Q} :
    i ∈ preparedIn l ↔ ∃ k, ∃ hk : k < l.length, l[k].prepOf = some i :=
  mem_collect_iff_getElem Cmd.prepOf

lemma mem_measuredIn {l : List (Cmd Q)} {i : Q} :
    i ∈ measuredIn l ↔ ∃ k, ∃ hk : k < l.length, l[k].measOf = some i :=
  mem_collect_iff_getElem Cmd.measOf

lemma preparedIn_take_succ {k : ℕ} (hk : k < P.cmds.length) :
    preparedIn (P.cmds.take (k + 1)) = preparedIn (P.cmds.take k) ∪ (P.cmds[k].prepOf).toFinset :=
  collect_take_succ Cmd.prepOf hk

lemma measuredIn_take_succ {k : ℕ} (hk : k < P.cmds.length) :
    measuredIn (P.cmds.take (k + 1)) = measuredIn (P.cmds.take k) ∪ (P.cmds[k].measOf).toFinset :=
  collect_take_succ Cmd.measOf hk

lemma preparedIn_take_subset (k : ℕ) : preparedIn (P.cmds.take k) ⊆ preparedIn P.cmds :=
  collect_take_subset Cmd.prepOf P.cmds k

lemma measuredIn_take_subset (k : ℕ) : measuredIn (P.cmds.take k) ⊆ measuredIn P.cmds :=
  collect_take_subset Cmd.measOf P.cmds k

lemma preparedIn_subset (hOn : P.OnSpace) : preparedIn P.cmds ⊆ P.V := by
  intro i hi
  obtain ⟨c, hc, h⟩ := (mem_collect Cmd.prepOf).1 hi
  exact hOn.2.2 c hc (Cmd.mem_qubits_of_prepOf h)

lemma measuredIn_subset (hOn : P.OnSpace) : measuredIn P.cmds ⊆ P.V := by
  intro i hi
  obtain ⟨c, hc, h⟩ := (mem_collect Cmd.measOf).1 hi
  exact hOn.2.2 c hc (Cmd.mem_qubits_of_measOf h)

lemma mem_implicitPrep {i : Q} :
    i ∈ P.implicitPrep ↔ i ∈ P.V ∧ i ∉ P.I ∧ i ∉ preparedIn P.cmds := by
  simp [implicitPrep, and_assoc]

lemma mem_live {k : ℕ} {i : Q} :
    i ∈ P.live k ↔ (i ∈ P.I ∨ i ∈ P.implicitPrep ∨ i ∈ preparedIn (P.cmds.take k)) ∧
      i ∉ measuredIn (P.cmds.take k) := by
  simp [live, preparedBefore, measuredBefore]

/-- A qubit prepared by a fresh `N` command is not an input (from `PrepFresh`). -/
lemma not_mem_I_of_mem_preparedIn (hF : P.PrepFresh) {i : Q} (hi : i ∈ preparedIn P.cmds) :
    i ∉ P.I := by
  obtain ⟨k, hk, h⟩ := mem_preparedIn.1 hi
  exact (hF k hk i h).1

/-! ### `Definiteness` -/

theorem runnable_definite (h : P.Runnable) : P.Definite := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, fun k hk i hi => (h1 k hk i hi).1, fun k hk hprep i hi => ?_,
    fun i hi => (h2 i hi).1⟩
  rcases (h1 k hk i hi).2 with h | h | h
  · exact absurd hprep h
  · exact Or.inl h
  · exact Or.inr (Finset.mem_union_right _ h)

theorem valid_implicit_iff :
    P.Valid ∧ P.implicitPrep = ∅ ↔ P.OnSpace ∧ P.Runnable ∧ P.PrepFresh := by
  constructor
  · rintro ⟨⟨hOn, ⟨h0, h1, h2, h3⟩, hF⟩, hImp⟩
    refine ⟨hOn, ⟨h0, fun k hk i hi => ⟨h1 k hk i hi, ?_⟩, fun i hi => ⟨h3 i hi, ?_⟩⟩, hF⟩
    · by_cases hp : P.cmds[k].prepOf = none
      · rcases h2 k hk hp i hi with h | h
        · exact Or.inr (Or.inl h)
        · rw [preparedBefore, hImp, Finset.empty_union] at h
          exact Or.inr (Or.inr h)
      · exact Or.inl hp
    · constructor
      · intro hp
        exact P.not_mem_I_of_mem_preparedIn hF hp
      · intro hI
        by_contra hp
        have hmem : i ∈ P.implicitPrep := (P.mem_implicitPrep).2 ⟨hi, hI, hp⟩
        rw [hImp] at hmem
        exact Finset.notMem_empty i hmem
  · rintro ⟨hOn, hR, hF⟩
    refine ⟨⟨hOn, P.runnable_definite hR, hF⟩, ?_⟩
    refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
    obtain ⟨hV, hI, hp⟩ := (P.mem_implicitPrep).1 hi
    exact hp ((hR.2.2 i hV).2.2 hI)

/-! ### `LiveSets` -/

theorem qubits_subset_live (hD : P.Definite) (k : ℕ) (hk : k < P.cmds.length)
    (hp : P.cmds[k].prepOf = none) : P.cmds[k].qubits ⊆ P.live k := by
  intro i hi
  rw [live, Finset.mem_sdiff]
  exact ⟨Finset.mem_union.2 (hD.2.2.1 k hk hp i hi), hD.2.1 k hk i hi⟩

theorem live_length (hOn : P.OnSpace) (hD : P.Definite) : P.live P.cmds.length = P.O := by
  ext i
  rw [mem_live, List.take_of_length_le le_rfl]
  constructor
  · rintro ⟨h, hm⟩
    have hV : i ∈ P.V := by
      rcases h with h | h | h
      · exact hOn.1 h
      · exact ((P.mem_implicitPrep).1 h).1
      · exact P.preparedIn_subset hOn h
    by_contra hO
    exact hm ((hD.2.2.2 i hV).2 hO)
  · intro hO
    have hV := hOn.2.1 hO
    refine ⟨?_, fun hm => (hD.2.2.2 i hV).1 hm hO⟩
    by_cases hI : i ∈ P.I
    · exact Or.inl hI
    · by_cases hp : i ∈ preparedIn P.cmds
      · exact Or.inr (Or.inr hp)
      · exact Or.inr (Or.inl ((P.mem_implicitPrep).2 ⟨hV, hI, hp⟩))

theorem live_zero : P.live 0 = P.I ∪ P.implicitPrep := by
  simp [live, preparedBefore, measuredBefore, preparedIn, measuredIn]

theorem live_subset (hOn : P.OnSpace) (k : ℕ) : P.live k ⊆ P.V := by
  intro i hi
  rcases ((P.mem_live).1 hi).1 with h | h | h
  · exact hOn.1 h
  · exact ((P.mem_implicitPrep).1 h).1
  · exact P.preparedIn_subset hOn (P.preparedIn_take_subset k h)

/-- The live set after position `k`, from the live set before it and the command at `k`. -/
lemma live_succ {k : ℕ} (hk : k < P.cmds.length) :
    P.live (k + 1) =
      (P.I ∪ (P.implicitPrep ∪ (preparedIn (P.cmds.take k) ∪ (P.cmds[k].prepOf).toFinset))) \
        (measuredIn (P.cmds.take k) ∪ (P.cmds[k].measOf).toFinset) := by
  rw [live, preparedBefore, measuredBefore, P.preparedIn_take_succ hk, P.measuredIn_take_succ hk]

lemma live_eq (k : ℕ) :
    P.live k = (P.I ∪ (P.implicitPrep ∪ preparedIn (P.cmds.take k))) \ measuredIn (P.cmds.take k) :=
  rfl

/-- **The step of every command** of a valid pattern. -/
theorem liveStep (hP : P.Valid) (k : ℕ) (hk : k < P.cmds.length) :
    P.cmds[k].LiveStep (P.live k) (P.live (k + 1)) := by
  obtain ⟨hOn, hD, hF⟩ := hP
  have hsub := P.qubits_subset_live hD k hk
  have d1 : ∀ i ∈ P.cmds[k].qubits, i ∉ measuredIn (P.cmds.take k) := hD.2.1 k hk
  have dF := hF k hk
  have himp : ∀ i ∈ P.cmds[k].prepOf, i ∉ P.implicitPrep := by
    intro i hi hmem
    exact ((P.mem_implicitPrep).1 hmem).2.2 (mem_preparedIn.2 ⟨k, hk, hi⟩)
  rw [P.live_succ hk, P.live_eq k]
  rw [P.live_eq k] at hsub
  generalize P.cmds[k] = c at hsub d1 dF himp ⊢
  generalize preparedIn (P.cmds.take k) = A at hsub d1 dF himp ⊢
  generalize measuredIn (P.cmds.take k) = M at hsub d1 dF himp ⊢
  generalize P.implicitPrep = B at hsub d1 dF himp ⊢
  cases c with
  | N i =>
    simp only [Cmd.LiveStep]
    have hiI := (dF i rfl).1
    have hiA := (dF i rfl).2
    have hiB := himp i rfl
    have hiM := d1 i (by simp [Cmd.qubits])
    refine ⟨?_, ?_⟩
    · simp [hiI, hiA, hiB]
    · ext x
      simp only [Cmd.prepOf, Cmd.measOf, Option.toFinset_some, Option.toFinset_none,
        Finset.union_empty, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases hx : x = i
      · subst hx
        simp [hiM]
      · simp [hx]
  | E i j h =>
    simp only [Cmd.LiveStep]
    have hs := hsub rfl
    refine ⟨hs (by simp [Cmd.qubits]), hs (by simp [Cmd.qubits]), ?_⟩
    simp [Cmd.prepOf, Cmd.measOf]
  | M i pl α s t =>
    simp only [Cmd.LiveStep]
    have hs := hsub rfl
    refine ⟨hs (by simp [Cmd.qubits]), ?_⟩
    ext x
    simp only [Cmd.prepOf, Cmd.measOf, Option.toFinset_some, Option.toFinset_none,
      Finset.union_empty, Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase,
      Finset.mem_singleton]
    tauto
  | X i s =>
    simp only [Cmd.LiveStep]
    have hs := hsub rfl
    refine ⟨hs (by simp [Cmd.qubits]), ?_⟩
    simp [Cmd.prepOf, Cmd.measOf]
  | Z i s =>
    simp only [Cmd.LiveStep]
    have hs := hsub rfl
    refine ⟨hs (by simp [Cmd.qubits]), ?_⟩
    simp [Cmd.prepOf, Cmd.measOf]

/-! ### `Counts` -/

theorem nodup_measured (hD : P.Definite) : (P.cmds.filterMap Cmd.measOf).Nodup :=
  nodup_collect Cmd.measOf fun k hk i hi =>
    hD.2.1 k hk i (Cmd.mem_qubits_of_measOf hi)

theorem measuredIn_eq (hOn : P.OnSpace) (hD : P.Definite) : measuredIn P.cmds = P.V \ P.O := by
  ext i
  rw [Finset.mem_sdiff]
  constructor
  · intro hm
    have hV := P.measuredIn_subset hOn hm
    exact ⟨hV, (hD.2.2.2 i hV).1 hm⟩
  · rintro ⟨hV, hO⟩
    exact (hD.2.2.2 i hV).2 hO

theorem nodup_prepared (hF : P.PrepFresh) : (P.cmds.filterMap Cmd.prepOf).Nodup :=
  nodup_collect Cmd.prepOf fun k hk i hi => (hF k hk i hi).2

theorem prepared_union (hP : P.Valid) : preparedIn P.cmds ∪ P.implicitPrep = P.V \ P.I := by
  obtain ⟨hOn, -, hF⟩ := hP
  ext i
  rw [Finset.mem_union, Finset.mem_sdiff, P.mem_implicitPrep]
  constructor
  · rintro (h | ⟨hV, hI, -⟩)
    · exact ⟨P.preparedIn_subset hOn h, P.not_mem_I_of_mem_preparedIn hF h⟩
    · exact ⟨hV, hI⟩
  · rintro ⟨hV, hI⟩
    by_cases hp : i ∈ preparedIn P.cmds
    · exact Or.inl hp
    · exact Or.inr ⟨hV, hI, hp⟩

theorem prepared_card (hP : P.Valid) :
    (P.cmds.filterMap Cmd.prepOf).length + P.implicitPrep.card = (P.V \ P.I).card := by
  rw [← P.prepared_union hP, Finset.card_union_of_disjoint, ← List.toFinset_card_of_nodup
    (P.nodup_prepared hP.2.2)]
  · rfl
  · exact Finset.disjoint_sdiff

end Pattern

/-- **The claim `Definiteness`.** -/
theorem definiteness : Definiteness.{u} := by
  intro Q _ P
  exact ⟨P.runnable_definite, P.valid_implicit_iff⟩

/-- **The claim `LiveSets`.** -/
theorem liveSets : LiveSets.{u} := by
  intro Q _ P
  refine ⟨fun hD k hk hp => ⟨P.qubits_subset_live hD k hk hp, hD.1 k hk⟩,
    fun hOn hD => P.live_length hOn hD, fun hP => ⟨P.live_zero, P.live_subset hP.1, ?_⟩⟩
  exact P.liveStep hP

/-- **The claim `Counts`.** -/
theorem counts : Counts.{u} := by
  intro Q _ P
  refine ⟨fun hOn hD => ⟨P.nodup_measured hD, P.measuredIn_eq hOn hD, ?_⟩,
    fun hP => ⟨P.nodup_prepared hP.2.2, P.prepared_union hP, P.prepared_card hP⟩⟩
  rw [← P.measuredIn_eq hOn hD]
  exact (List.toFinset_card_of_nodup (P.nodup_measured hD)).symm

end QCertBench.PATTERN
