import QCertBench.SIGNALSHIFT.ZShift
import QCertBench.PATTERNSEM.Valid

/-!
# SIGNALSHIFT: signal shifting keeps the meaning of a pattern (helper `signalShift_sound`)

Not a claim of the item (`ITEM.md`, R1 and issue SIGNALSHIFT-1: DKP07 gives the rules other than
Eq. (6) only "merely propagate" and "Clearly"); proved here for the later items whose proofs use
signal shifting.

* **One shift.** For the outcome map `σ` and the shift of `ᵗ[M_i^α]ˢ`, let
  `σ' = σ[σ(i) + t_σ/i]`. Eq. (6) (`step_zshift`) turns the measurement on `σ` into the shifted
  measurement on `σ'`, and each later command with the substitution, run on `σ'`, is the command
  run on `σ` (`runTo_map_shift`, from `eval_shiftSig`). `σ ↦ σ'` is an involution.
* **All shifts** (`shift_run`): along `shiftList`, the composite of these relabellings is an
  injective map `τ` of outcome maps that changes only the outcomes of measured qubits, with
  `run (τ σ) (shiftList l) = run σ l`.
* **The pattern** (`signalShift_sound`): the preparations at the start pass unchanged, so the branch
  maps of the signal-shifted pattern are those of the pattern after the bijection `τ` of outcome
  strings, and the realized maps (sums over all branches) are equal. The signal-shifted pattern is
  again valid and in standard form.
-/

namespace QCertBench.SIGNALSHIFT

open QCertBench.PATTERN QCertBench.PATTERNSEM QCertBench.STANDARD QCertBench.CPTP

variable {Q : Type*} [DecidableEq Q]

/-! ## Runs to a fixed register -/

/-- The run of `l` from the live set `S`, identified with the register of `T` at the end. -/
noncomputable def runTo (σ : Q → Fin 2) (l : List (Cmd Q)) (S T : Finset Q) : Reg S →ₗ[ℂ] Reg T :=
  castReg (liveAfter l S) T ∘ₗ run σ l S

lemma runTo_cons (σ : Q → Fin 2) (c : Cmd Q) (l : List (Cmd Q)) (S T : Finset Q) :
    runTo σ (c :: l) S T = runTo σ l (nextLive c S) T ∘ₗ step σ c S :=
  rfl

/-! ## Measured qubits -/

lemma measuredIn_cons_subset (c : Cmd Q) (l : List (Cmd Q)) : measuredIn l ⊆ measuredIn (c :: l) := by
  intro a ha
  simp only [measuredIn, List.mem_toFinset] at ha ⊢
  exact ((List.sublist_cons_self c l).filterMap _).subset ha

lemma not_mem_measuredIn_of_nodup {c : Cmd Q} {l : List (Cmd Q)} {j : Q}
    (hn : ((c :: l).filterMap Cmd.measOf).Nodup) (hj : c.measOf = some j) : j ∉ measuredIn l := by
  rw [List.filterMap_cons_some hj, List.nodup_cons] at hn
  simpa [measuredIn] using hn.1

omit [DecidableEq Q] in
lemma nodup_tail {c : Cmd Q} {l : List (Cmd Q)} (hn : ((c :: l).filterMap Cmd.measOf).Nodup) :
    (l.filterMap Cmd.measOf).Nodup :=
  hn.sublist ((List.sublist_cons_self c l).filterMap _)

/-! ## One shift -/

/-- **The later commands of one shift**: run with the substitution on the shifted outcome map, they
give the run on the old outcome map. -/
theorem runTo_map_shift (σ : Q → Fin 2) (i : Q) (t : Signal Q) (ht : i ∉ t.dom) :
    ∀ (l : List (Cmd Q)) (S T : Finset Q), (∀ c ∈ l, ∀ j, c.measOf = some j → j ≠ i) →
      runTo (Function.update σ i (σ i + t.eval σ)) (l.map (shiftCmd i t)) S T = runTo σ l S T
  | [], _, _, _ => rfl
  | c :: l, S, T, h => by
    have ih := fun S' => runTo_map_shift σ i t ht l S' T
      (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have hev : ∀ u : Signal Q, (shiftSig i t u).eval (Function.update σ i (σ i + t.eval σ)) =
        u.eval σ := fun u => eval_shiftSig i t u σ ht
    cases c with
    | N j =>
      rw [List.map_cons, runTo_cons, runTo_cons, ih]
      rfl
    | E j k hjk =>
      rw [List.map_cons, runTo_cons, runTo_cons, ih]
      rfl
    | M j p α s r =>
      have hj : j ≠ i := h _ List.mem_cons_self j rfl
      rw [List.map_cons, runTo_cons, runTo_cons, ih]
      have hst : step (Function.update σ i (σ i + t.eval σ)) (shiftCmd i t (.M j p α s r)) S =
          step σ (.M j p α s r) S := by
        simp only [shiftCmd, step, hev, Function.update_of_ne hj]
        rfl
      rw [hst]
      rfl
    | X j s =>
      rw [List.map_cons, runTo_cons, runTo_cons, ih]
      have hst : step (Function.update σ i (σ i + t.eval σ)) (shiftCmd i t (.X j s)) S =
          step σ (.X j s) S := by
        simp only [shiftCmd, step, hev]
        rfl
      rw [hst]
      rfl
    | Z j s =>
      rw [List.map_cons, runTo_cons, runTo_cons, ih]
      have hst : step (Function.update σ i (σ i + t.eval σ)) (shiftCmd i t (.Z j s)) S =
          step σ (.Z j s) S := by
        simp only [shiftCmd, step, hev]
        rfl
      rw [hst]
      rfl

/-- The shift of the outcome of `i` by `t` is an involution (`t` does not depend on `s_i`). -/
lemma shiftOut_invol (σ : Q → Fin 2) (i : Q) (t : Signal Q) (ht : i ∉ t.dom) :
    Function.update (Function.update σ i (σ i + t.eval σ)) i
        (Function.update σ i (σ i + t.eval σ) i +
          t.eval (Function.update σ i (σ i + t.eval σ))) = σ := by
  rw [eval_update_of_not_mem t σ ht, Function.update_self, add_assoc, Signal.fin2_add_self,
    add_zero, Function.update_idem, Function.update_eq_self]

/-- Causality survives the substitution of a signal that depends only on earlier outcomes. -/
lemma causal_map_shift (i : Q) (t : Signal Q) : ∀ l : List (Cmd Q),
    Disjoint t.dom (measuredIn l) → Causal l → Causal (l.map (shiftCmd i t))
  | [], _, _ => trivial
  | c :: l, hd, ⟨h1, h2⟩ => by
    refine ⟨?_, causal_map_shift i t l (hd.mono_right (measuredIn_cons_subset c l)) h2⟩
    rw [← List.map_cons, measuredIn_map_shiftCmd, Finset.disjoint_left]
    intro a ha hm
    rcases dom_shiftCmd ha with h | ⟨h, -⟩
    · exact Finset.disjoint_left.1 h1 h hm
    · exact Finset.disjoint_left.1 hd h hm

/-! ## All shifts -/

/-- **The runs of the signal-shifted list** are those of the list after an injective change `τ` of
the outcome maps, which changes only the outcomes of measured qubits. -/
theorem shift_run : ∀ l : List (Cmd Q), Causal l → (l.filterMap Cmd.measOf).Nodup →
    ∃ τ : (Q → Fin 2) → (Q → Fin 2), Function.Injective τ ∧
      (∀ σ a, a ∉ measuredIn l → τ σ a = σ a) ∧
      ∀ σ (S T : Finset Q), runTo (τ σ) (shiftList l) S T = runTo σ l S T
  | [], _, _ => ⟨id, Function.injective_id, fun _ _ _ => rfl, fun σ S T => by rw [shiftList_nil]; rfl⟩
  | c :: l, hc, hn => by
    have hc' : Causal l := hc.2
    have hn' := nodup_tail hn
    by_cases hX : IsXYMeas c
    · obtain ⟨i, α, s, t, rfl⟩ := hX
      have hdisj := hc.1
      have hiM : i ∈ measuredIn (Cmd.M i .XY α s t :: l) := by simp [measuredIn, Cmd.measOf]
      have his : i ∉ s.dom := fun h => Finset.disjoint_left.1 hdisj (Finset.mem_union_left _ h) hiM
      have hit : i ∉ t.dom := fun h => Finset.disjoint_left.1 hdisj (Finset.mem_union_right _ h) hiM
      have hil : i ∉ measuredIn l := not_mem_measuredIn_of_nodup hn rfl
      have hne : ∀ d ∈ l, ∀ j, d.measOf = some j → j ≠ i := by
        rintro d hd j hj rfl
        exact hil (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨d, hd, hj⟩))
      have htl : Disjoint t.dom (measuredIn l) := Finset.disjoint_of_subset_left
        (Finset.subset_union_right) (hdisj.mono_right (measuredIn_cons_subset _ l))
      have hsl : Disjoint s.dom (measuredIn l) := Finset.disjoint_of_subset_left
        (Finset.subset_union_left) (hdisj.mono_right (measuredIn_cons_subset _ l))
      have hn'' : ((l.map (shiftCmd i t)).filterMap Cmd.measOf).Nodup := by
        rw [List.filterMap_map]
        convert hn' using 1
        exact List.filterMap_congr fun c _ => by
          simp only [Function.comp_apply, ← measOf_skel (shiftCmd i t c), skel_shiftCmd, measOf_skel]
      obtain ⟨τ', hinj, hfix, hrun⟩ := shift_run (l.map (shiftCmd i t))
        (causal_map_shift i t l htl hc') hn''
      have hfix' : ∀ σ a, a ∉ measuredIn l → τ' σ a = σ a := fun σ a ha =>
        hfix σ a (by rw [measuredIn_map_shiftCmd]; exact ha)
      refine ⟨fun σ => τ' (Function.update σ i (σ i + t.eval σ)), ?_, ?_, ?_⟩
      · intro σ σ' h
        have h1 := congrArg (fun σ => Function.update σ i (σ i + t.eval σ)) (hinj h)
        simpa only [shiftOut_invol _ i t hit] using h1
      · intro σ a ha
        show τ' (Function.update σ i (σ i + t.eval σ)) a = σ a
        rw [hfix' _ a fun h => ha (measuredIn_cons_subset _ l h)]
        exact Function.update_of_ne (by rintro rfl; exact ha hiM) _ _
      · intro σ S T
        have hstep : step (τ' (Function.update σ i (σ i + t.eval σ))) (.M i .XY α s Signal.zero) S =
            step σ (.M i .XY α s t) S := by
          rw [step_zshift σ i α s t S his]
          refine step_congr _ _ (fun a ha => ?_) (fun j hj => ?_)
          · simp only [Cmd.dom, Signal.zero, Finset.union_empty] at ha
            exact hfix' _ a (Finset.disjoint_left.1 hsl ha)
          · cases hj
            exact hfix' _ i hil
        rw [shiftList_cons_M, runTo_cons, hrun, runTo_map_shift σ i t hit l _ T hne, hstep]
        rfl
    · obtain ⟨τ, hinj, hfix, hrun⟩ := shift_run l hc' hn'
      refine ⟨τ, hinj, fun σ a ha => hfix σ a fun h => ha (measuredIn_cons_subset c l h),
        fun σ S T => ?_⟩
      have hstep : step (τ σ) c S = step σ c S := by
        refine step_congr c S (fun a ha => hfix σ a fun hm => ?_) (fun j hj => hfix σ j ?_)
        · exact Finset.disjoint_left.1 hc.1 ha (measuredIn_cons_subset c l hm)
        · exact not_mem_measuredIn_of_nodup hn hj
      rw [shiftList_cons_of_not c l hX, runTo_cons, hrun, runTo_cons, hstep]
  termination_by l => l.length
  decreasing_by all_goals simp

/-! ## Causality and validity of the signal-shifted list -/

lemma causal_shiftList : ∀ l : List (Cmd Q), Causal l → Causal (shiftList l)
  | [], _ => by rw [shiftList_nil]; trivial
  | c :: l, hc => by
    by_cases hX : IsXYMeas c
    · obtain ⟨i, α, s, t, rfl⟩ := hX
      have hdisj := hc.1
      have htl : Disjoint t.dom (measuredIn l) := Finset.disjoint_of_subset_left
        (Finset.subset_union_right) (hdisj.mono_right (measuredIn_cons_subset _ l))
      have hm := measuredIn_shiftList (Cmd.M i .XY α s t :: l)
      rw [shiftList_cons_M] at hm ⊢
      refine ⟨?_, causal_shiftList _ (causal_map_shift i t l htl hc.2)⟩
      rw [hm]
      exact Finset.disjoint_of_subset_left (by simp [Cmd.dom, Signal.zero]) hdisj
    · have hm := measuredIn_shiftList (c :: l)
      rw [shiftList_cons_of_not c l hX] at hm ⊢
      exact ⟨by rw [hm]; exact hc.1, causal_shiftList l hc.2⟩
  termination_by l => l.length
  decreasing_by all_goals simp

/-- The domains of the signal-shifted list come from the domains of the list. -/
lemma dom_shiftList : ∀ (l : List (Cmd Q)), ∀ c ∈ shiftList l, ∀ a ∈ c.dom, ∃ d ∈ l, a ∈ d.dom
  | [], c, hc, _, _ => by rw [shiftList_nil] at hc; simp at hc
  | c :: l, c', hc', a, ha => by
    by_cases hX : IsXYMeas c
    · obtain ⟨i, α, s, t, rfl⟩ := hX
      rw [shiftList_cons_M] at hc'
      rcases List.mem_cons.1 hc' with rfl | h
      · refine ⟨_, List.mem_cons_self, ?_⟩
        simp only [Cmd.dom, Signal.zero, Finset.union_empty] at ha
        exact Finset.mem_union_left _ ha
      · obtain ⟨d', hd', had'⟩ := dom_shiftList (l.map (shiftCmd i t)) c' h a ha
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
        rcases dom_shiftCmd had' with h1 | ⟨h1, -⟩
        · exact ⟨d, List.mem_cons_of_mem _ hd, h1⟩
        · exact ⟨_, List.mem_cons_self, Finset.mem_union_right _ h1⟩
    · rw [shiftList_cons_of_not c l hX] at hc'
      rcases List.mem_cons.1 hc' with rfl | h
      · exact ⟨_, List.mem_cons_self, ha⟩
      · obtain ⟨d, hd, had⟩ := dom_shiftList l c' h a ha
        exact ⟨d, List.mem_cons_of_mem _ hd, had⟩
  termination_by l => l.length
  decreasing_by all_goals simp

lemma disjoint_drop_of_causal : ∀ (l : List (Cmd Q)), Causal l →
    ∀ k (hk : k < l.length), Disjoint l[k].dom (measuredIn (l.drop k))
  | [], _, _, hk => absurd hk (by simp)
  | _ :: _, h, 0, _ => by simpa using h.1
  | _ :: l, h, k + 1, hk => by
    simpa using disjoint_drop_of_causal l h.2 k (by simpa using hk)

lemma measuredIn_take_drop (l : List (Cmd Q)) (k : ℕ) :
    measuredIn l = measuredIn (l.take k) ∪ measuredIn (l.drop k) := by
  conv_lhs => rw [← List.take_append_drop k l]
  rw [measuredIn, measuredIn, measuredIn, List.filterMap_append, List.toFinset_append]

omit [DecidableEq Q] in
lemma filterMap_eq_of_skel {l l' : List (Cmd Q)} (h : l'.map skel = l.map skel) {β : Type*}
    (f : Cmd Q → Option β) (hf : ∀ c, f (skel c) = f c) : l'.filterMap f = l.filterMap f := by
  have e : ∀ L : List (Cmd Q), L.filterMap f = (L.map skel).filterMap f := fun L => by
    rw [List.filterMap_map]
    exact List.filterMap_congr fun c _ => (hf c).symm
  rw [e l', e l, h]

/-- **The signal-shifted pattern of a valid pattern is valid.** -/
theorem valid_signalShift (P : Pattern Q) (hP : P.Valid) : (signalShift P).Valid := by
  obtain ⟨hOn, ⟨h0, h1, h2, h3⟩, hF⟩ := hP
  have hs := map_skel_shiftList P.cmds
  have hlen : ∀ k, k < (shiftList P.cmds).length → k < P.cmds.length := fun k hk => by
    rwa [length_shiftList] at hk
  have hsk : ∀ k (hk : k < (shiftList P.cmds).length),
      skel (shiftList P.cmds)[k] = skel (P.cmds[k]'(hlen k hk)) := fun k hk => by
    have := List.getElem_of_eq hs (by simpa using hk)
    simpa using this
  have hsk' : ∀ k (hk : k < (signalShift P).cmds.length),
      skel (signalShift P).cmds[k] = skel (P.cmds[k]'(hlen k hk)) := hsk
  have htk : ∀ k, ((shiftList P.cmds).take k).map skel = (P.cmds.take k).map skel := fun k => by
    rw [List.map_take, List.map_take, hs]
  have hmt : ∀ k, measuredIn ((shiftList P.cmds).take k) = measuredIn (P.cmds.take k) := fun k => by
    rw [measuredIn, measuredIn, filterMap_eq_of_skel (htk k) _ measOf_skel]
  have hpt : ∀ k, preparedIn ((shiftList P.cmds).take k) = preparedIn (P.cmds.take k) := fun k => by
    rw [preparedIn, preparedIn, filterMap_eq_of_skel (htk k) _ prepOf_skel]
  have hip : (signalShift P).implicitPrep = P.implicitPrep := by
    simp only [Pattern.implicitPrep, signalShift, preparedIn_shiftList]
  have hcaus := causal_shiftList P.cmds (causal_cmds P ⟨h0, h1, h2, h3⟩)
  refine ⟨⟨hOn.1, hOn.2.1, fun c hc => ?_⟩, ⟨fun k hk => ?_, fun k hk i hi => ?_,
    fun k hk hp i hi => ?_, fun i hi => ?_⟩, fun k hk i hi => ?_⟩
  · obtain ⟨d, hd, hdc⟩ := exists_skel_of_mem hc
    rw [← qubits_skel, ← hdc, qubits_skel]
    exact hOn.2.2 d hd
  · show (shiftList P.cmds)[k].dom ⊆ measuredIn ((shiftList P.cmds).take k)
    intro a ha
    obtain ⟨d, hd, had⟩ := dom_shiftList P.cmds _ (List.getElem_mem hk) a ha
    obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hd
    have hall : a ∈ measuredIn (shiftList P.cmds) := by
      rw [measuredIn_shiftList]
      exact P.measuredIn_take_subset k' (h0 k' hk' had)
    rw [measuredIn_take_drop _ k] at hall
    rcases Finset.mem_union.1 hall with h | h
    · exact h
    · exact absurd h (Finset.disjoint_left.1 (disjoint_drop_of_causal _ hcaus k hk) ha)
  · show i ∉ measuredIn ((shiftList P.cmds).take k)
    rw [hmt]
    rw [← qubits_skel, hsk' k hk, qubits_skel] at hi
    exact h1 k (hlen k hk) i hi
  · rw [← prepOf_skel, hsk' k hk, prepOf_skel] at hp
    rw [← qubits_skel, hsk' k hk, qubits_skel] at hi
    show i ∈ P.I ∨ i ∈ (signalShift P).implicitPrep ∪ preparedIn ((shiftList P.cmds).take k)
    rw [hip, hpt]
    exact h2 k (hlen k hk) hp i hi
  · show i ∈ measuredIn (shiftList P.cmds) ↔ i ∉ P.O
    rw [measuredIn_shiftList]
    exact h3 i hi
  · rw [← prepOf_skel, hsk' k hk, prepOf_skel] at hi
    show i ∉ P.I ∧ i ∉ preparedIn ((shiftList P.cmds).take k)
    rw [hpt]
    exact hF k (hlen k hk) i hi

/-! ## The pattern -/

lemma startCmds_signalShift (P : Pattern Q) : startCmds (signalShift P) = startCmds P := by
  simp only [startCmds, Pattern.implicitPrep, signalShift, preparedIn_shiftList]

lemma runCmds_signalShift (P : Pattern Q) : runCmds (signalShift P) = shiftList (runCmds P) := by
  rw [runCmds, runCmds, startCmds_signalShift, startCmds, shiftList_map_N_append]
  rfl

/-- **The branch maps of the signal-shifted pattern** are those of the pattern after a bijection of
the outcome strings. -/
theorem branchMap_signalShift (P : Pattern Q) (hP : P.Valid) :
    ∃ τ : Outcomes P ≃ Outcomes P, ∀ s, branchMap (signalShift P) (τ s) = branchMap P s := by
  obtain ⟨-, -, hmeas, hnd, hcaus⟩ := runCmds_facts P hP
  obtain ⟨τ, hinj, hfix, hrun⟩ := shift_run (runCmds P) hcaus hnd
  let τP : Outcomes P → Outcomes P := fun s a => τ (outcomeMap P s) a.1
  have hom : ∀ s, outcomeMap P (τP s) = τ (outcomeMap P s) := by
    intro s
    funext a
    by_cases ha : a ∈ P.V \ P.O
    · simp [outcomeMap, ha, τP]
    · rw [hfix _ a (by rw [hmeas]; exact ha)]
      simp [outcomeMap, ha]
  have hinjP : Function.Injective τP := by
    intro s s' h
    have h1 : outcomeMap P s = outcomeMap P s' := hinj (by rw [← hom, ← hom, h])
    funext a
    have := congrFun h1 a.1
    simpa [outcomeMap, a.2] using this
  refine ⟨Equiv.ofBijective τP ⟨hinjP, Finite.surjective_of_injective hinjP⟩, fun s => ?_⟩
  show runTo (outcomeMap P (τP s)) (runCmds (signalShift P)) P.I P.O =
    runTo (outcomeMap P s) (runCmds P) P.I P.O
  rw [runCmds_signalShift, hom, hrun]

omit [DecidableEq Q] in
/-- A Kraus map does not change when its operators are reindexed by a bijection. -/
lemma krausMap_reindex {X Y S : Type*} [Fintype X] [DecidableEq X] [Fintype S] (e : S ≃ S)
    (A : S → Matrix Y X ℂ) : krausMap (fun s => A (e s)) (fun s => A (e s)) = krausMap A A := by
  apply LinearMap.ext
  intro M
  show ∑ s, A (e s) * M * (A (e s)).conjTranspose = ∑ s, A s * M * (A s).conjTranspose
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- **Signal shifting keeps the realized map** (the sum over all branches). -/
theorem realize_signalShift (P : Pattern Q) (hP : P.Valid) : realize (signalShift P) = realize P := by
  obtain ⟨τ, hτ⟩ := branchMap_signalShift P hP
  have hfun : branchMat (signalShift P) = fun s => branchMat P (τ.symm s) := by
    funext s
    simp only [branchMat]
    rw [← hτ (τ.symm s)]
    exact congrArg (fun x => linMat (branchMap (signalShift P) x)) (τ.apply_symm_apply s).symm
  show krausMap (branchMat (signalShift P)) (branchMat (signalShift P)) =
    krausMap (branchMat P) (branchMat P)
  rw [hfun]
  exact krausMap_reindex τ.symm (branchMat P)

/-- **Signal shifting is sound** (helper for later items; not a claim of the item, `ITEM.md` R1,
issue SIGNALSHIFT-1). For a valid pattern in standard form with `(X, Y)` measurements, the
signal-shifted pattern is valid, in standard form and has `(X, Y)` measurements only; its branch
maps are those of the pattern after a bijection of the outcome strings, and the realized maps are
equal. -/
theorem signalShift_sound (P : Pattern Q) (hP : P.Valid) (hN : NEMC P.cmds) (hX : OnlyXY P) :
    (signalShift P).Valid ∧ NEMC (signalShift P).cmds ∧ OnlyXY (signalShift P) ∧
      (∃ τ : Outcomes P ≃ Outcomes P, ∀ s, branchMap (signalShift P) (τ s) = branchMap P s) ∧
      realize (signalShift P) = realize P :=
  ⟨valid_signalShift P hP, nemc_shiftList hN,
    onlyXYL_of_map_skel (map_skel_shiftList P.cmds) hX, branchMap_signalShift P hP,
    realize_signalShift P hP⟩

end QCertBench.SIGNALSHIFT
