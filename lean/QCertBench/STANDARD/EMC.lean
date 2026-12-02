import QCertBench.STANDARD.Confluence

/-!
# STANDARD: Theorem 3, the EMC form of the standard pattern

DKP07's argument (pp. 17–18): if a standard pattern were not in EMC form, it would contain `E` right
after a non-`E` command `A`, or a correction right before a non-correction `A`. In the first case
`A` and the `E` share a qubit (else a free commutation applies), `A` is not a correction (else `EX`
or `EZ` applies), and a measurement of a qubit of the `E` is what (D1) forbids; in the second case
`A` shares the correction's qubit and is an `E` (`EX`, `EZ`) or a measurement (`MX`, `MZ`). The
conditions this uses are (D1), no `N` command and `(X, Y)` measurements only (issue STANDARD-2);
they are kept by every rewrite step (DKP07 p. 15: "Condition (D) is easily seen to be preserved
under rewriting", proved here for (D1) as `listStep_good`).

(D1) is handled in the recursive form `Good` (no command acts on a qubit measured before it), equal
to item PATTERN's positional `D1` (`d1_iff`). In a standard pattern with these conditions every
two adjacent commands are in rank order `E < M < C` (`pair_rank`), so the list is in EMC form.
-/

namespace QCertBench.STANDARD

open QCertBench.PATTERN Relation

variable {Q : Type*} [DecidableEq Q]

/-! ## (D1) as a recursion -/

/-- No command of the list acts on a qubit of `M` or on a qubit measured earlier in the list. -/
def Good : Finset Q → List (Cmd Q) → Prop
  | _, [] => True
  | M, c :: l => Disjoint c.qubits M ∧ Good (M ∪ c.measOf.toFinset) l

lemma measuredIn_nil : measuredIn ([] : List (Cmd Q)) = ∅ := rfl

lemma measuredIn_cons (c : Cmd Q) (l : List (Cmd Q)) :
    measuredIn (c :: l) = c.measOf.toFinset ∪ measuredIn l := by
  cases h : c.measOf with
  | none => simp [measuredIn, h]
  | some i => simp [measuredIn, h]

lemma measuredIn_append (l₁ l₂ : List (Cmd Q)) :
    measuredIn (l₁ ++ l₂) = measuredIn l₁ ∪ measuredIn l₂ := by
  simp [measuredIn, List.filterMap_append, List.toFinset_append]

lemma good_iff : ∀ (l : List (Cmd Q)) (M : Finset Q),
    Good M l ↔ ∀ k (hk : k < l.length), Disjoint l[k].qubits (M ∪ measuredIn (l.take k))
  | [], M => by simp [Good]
  | c :: l, M => by
    rw [Good, good_iff l]
    constructor
    · rintro ⟨h0, h⟩ k hk
      cases k with
      | zero =>
        rw [List.getElem_cons_zero, List.take_zero, measuredIn_nil, Finset.union_empty]
        exact h0
      | succ k =>
        have := h k (by simpa using hk)
        simpa [measuredIn_cons, Finset.union_assoc] using this
    · intro h
      have h0 := h 0 (by simp)
      rw [List.getElem_cons_zero, List.take_zero, measuredIn_nil, Finset.union_empty] at h0
      refine ⟨h0, fun k hk => ?_⟩
      have := h (k + 1) (by simpa using hk)
      simpa [measuredIn_cons, Finset.union_assoc] using this

/-- **(D1) is `Good ∅`.** -/
lemma d1_iff (P : Pattern Q) : P.D1 ↔ Good ∅ P.cmds := by
  rw [good_iff]
  simp [Pattern.D1, Pattern.measuredBefore, Finset.disjoint_left]

lemma good_append : ∀ (l₁ l₂ : List (Cmd Q)) (M : Finset Q),
    Good M (l₁ ++ l₂) ↔ Good M l₁ ∧ Good (M ∪ measuredIn l₁) l₂
  | [], l₂, M => by simp [Good, measuredIn_nil]
  | c :: l₁, l₂, M => by
    rw [List.cons_append, Good, Good, good_append l₁ l₂, measuredIn_cons, Finset.union_assoc,
      and_assoc]

omit [DecidableEq Q] in
lemma measOf_eq_none_of_isCorr {c : Cmd Q} (h : IsCorr c) : c.measOf = none := by
  cases c <;> simp_all [IsCorr, Cmd.measOf]

lemma measOf_toFinset_subset (c : Cmd Q) : c.measOf.toFinset ⊆ c.qubits := by
  cases c <;> simp [Cmd.measOf, Cmd.qubits]

lemma rule_measuredIn {lhs rhs : List (Cmd Q)} (h : Rule lhs rhs) :
    measuredIn rhs = measuredIn lhs := by
  cases h with
  | commE a i j h ha hd =>
    simp only [measuredIn_cons, measuredIn_nil]
    simp [Cmd.measOf, Finset.union_comm]
  | commC c a hc ha hd =>
    simp only [measuredIn_cons, measuredIn_nil, measOf_eq_none_of_isCorr hc]
    simp
  | _ => simp [measuredIn_cons, measuredIn_nil, Cmd.measOf]

lemma rule_good {lhs rhs : List (Cmd Q)} (h : Rule lhs rhs) (M : Finset Q) :
    Good M lhs → Good M rhs := by
  cases h with
  | ex₁ i j h s =>
    simp only [Good, Cmd.qubits, Cmd.measOf, Option.toFinset_none, Finset.union_empty]
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    tauto
  | ex₂ i j h s =>
    simp only [Good, Cmd.qubits, Cmd.measOf, Option.toFinset_none, Finset.union_empty]
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    tauto
  | ez₁ i j h s =>
    simp only [Good, Cmd.qubits, Cmd.measOf, Option.toFinset_none, Finset.union_empty]
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    tauto
  | ez₂ i j h s =>
    simp only [Good, Cmd.qubits, Cmd.measOf, Option.toFinset_none, Finset.union_empty]
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    tauto
  | mx i α s t r =>
    simp only [Good, Cmd.qubits, Cmd.measOf, Option.toFinset_none, Finset.union_empty]
    tauto
  | mz i α s t r =>
    simp only [Good, Cmd.qubits, Cmd.measOf, Option.toFinset_none, Finset.union_empty]
    tauto
  | commE a i j h ha hd =>
    simp only [Good, Cmd.measOf, Option.toFinset_none, Finset.union_empty]
    rintro ⟨h1, h2, -⟩
    exact ⟨h2.mono_right Finset.subset_union_left, h1, trivial⟩
  | commC c a hc ha hd =>
    simp only [Good, measOf_eq_none_of_isCorr hc, Option.toFinset_none, Finset.union_empty]
    rintro ⟨h1, h2, -⟩
    refine ⟨h2, Finset.disjoint_union_right.2 ⟨h1, ?_⟩, trivial⟩
    exact hd.mono_right (measOf_toFinset_subset a)

/-- **(D1) is kept by a rewrite step.** -/
lemma listStep_good {l l' : List (Cmd Q)} (h : ListStep l l') (M : Finset Q) :
    Good M l → Good M l' := by
  obtain ⟨pre, lhs, rhs, post, hr, rfl, rfl⟩ := h
  simp only [List.append_assoc, good_append]
  rintro ⟨h1, h2, h3⟩
  exact ⟨h1, rule_good hr _ h2, by rwa [rule_measuredIn hr]⟩

/-! ## No `N` command, `(X, Y)` measurements only -/

/-- The measurements of the list are in the `(X, Y)` plane. -/
def OnlyXYL (l : List (Cmd Q)) : Prop :=
  ∀ c ∈ l, ∀ (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q), c = .M i p α s t → p = .XY

lemma rule_mem {lhs rhs : List (Cmd Q)} (h : Rule lhs rhs) :
    ∀ x ∈ rhs, x ∈ lhs ∨ IsCorr x ∨ ∃ (i : Q) (α : ℝ) (s t : Signal Q), x = .M i .XY α s t := by
  cases h <;> intro x hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl | rfl <;> simp [IsCorr]

lemma listStep_noPrep {l l' : List (Cmd Q)} (h : ListStep l l') :
    (∀ c ∈ l, ¬ IsPrep c) → ∀ c ∈ l', ¬ IsPrep c := by
  obtain ⟨pre, lhs, rhs, post, hr, rfl, rfl⟩ := h
  intro hl x hx
  simp only [List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact hl x (by simp [hx])
  · rcases rule_mem hr x hx with hx' | hx' | ⟨i, α, s, t, rfl⟩
    · exact hl x (by simp [hx'])
    · cases x <;> simp_all [IsCorr, IsPrep]
    · simp [IsPrep]
  · exact hl x (by simp [hx])

lemma listStep_onlyXY {l l' : List (Cmd Q)} (h : ListStep l l') : OnlyXYL l → OnlyXYL l' := by
  obtain ⟨pre, lhs, rhs, post, hr, rfl, rfl⟩ := h
  intro hl x hx
  simp only [List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact hl x (by simp [hx])
  · rcases rule_mem hr x hx with hx' | hx' | ⟨i, α, s, t, rfl⟩
    · exact hl x (by simp [hx'])
    · intro i p α s t he
      subst he
      simp [IsCorr] at hx'
    · intro i' p α' s' t' he
      cases he
      rfl
  · exact hl x (by simp [hx])

/-! ## Adjacent commands of a standard pattern -/

/-- The rank of a command in the order `N < E < M < C`. -/
def cmdRank : Cmd Q → ℕ
  | .N _ => 0
  | .E _ _ _ => 1
  | .M _ _ _ _ _ => 2
  | .X _ _ => 3
  | .Z _ _ => 3

/-- **Two adjacent commands** of a standard pattern with (D1), no `N` and `(X, Y)` measurements are
in rank order. -/
lemma pair_rank {M : Finset Q} {x y : Cmd Q} (hg : Good M [x, y]) (hx : ¬ IsPrep x)
    (hy : ¬ IsPrep y) (hyXY : ∀ (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q), y = .M i p α s t → p = .XY)
    (hno : ∀ r, ¬ Rule [x, y] r) : cmdRank x ≤ cmdRank y := by
  cases x with
  | N i => exact absurd trivial hx
  | E i j h => cases y <;> simp_all [cmdRank, IsPrep]
  | M k p α s t =>
    cases y with
    | N i => exact absurd trivial hy
    | E i j h =>
      exfalso
      obtain ⟨-, h2, -⟩ := hg
      refine hno _ (Rule.commE (.M k p α s t) i j h (by simp [IsEnt]) ?_)
      have : Disjoint ({i, j} : Finset Q) {k} := h2.mono_right (by simp [Cmd.measOf])
      simpa [Cmd.qubits] using this.symm
    | _ => simp [cmdRank]
  | X l r =>
    cases y with
    | N i => exact absurd trivial hy
    | E i j h =>
      exfalso
      obtain ⟨τ, hτ, -⟩ := corr_E_step (c := .X l r) trivial i j h
      exact hno _ hτ
    | M k p α s t =>
      exfalso
      by_cases hlk : l = k
      · subst hlk
        have hp := hyXY l p α s t rfl
        subst hp
        exact hno _ (Rule.mx l α s t r)
      · exact hno _ (Rule.commC (.X l r) (.M k p α s t) trivial (by simp [IsCorr])
          (by simp [Cmd.qubits, hlk]))
    | _ => simp [cmdRank]
  | Z l r =>
    cases y with
    | N i => exact absurd trivial hy
    | E i j h =>
      exfalso
      obtain ⟨τ, hτ, -⟩ := corr_E_step (c := .Z l r) trivial i j h
      exact hno _ hτ
    | M k p α s t =>
      exfalso
      by_cases hlk : l = k
      · subst hlk
        have hp := hyXY l p α s t rfl
        subst hp
        exact hno _ (Rule.mz l α s t r)
      · exact hno _ (Rule.commC (.Z l r) (.M k p α s t) trivial (by simp [IsCorr])
          (by simp [Cmd.qubits, hlk]))
    | _ => simp [cmdRank]

/-- In a list with no rewrite step, (D1), no `N` and `(X, Y)` measurements, adjacent commands are
in rank order. -/
lemma chain_of_standard : ∀ (l : List (Cmd Q)) (M : Finset Q), Good M l → (∀ c ∈ l, ¬ IsPrep c) →
    OnlyXYL l → (∀ l', ¬ ListStep l l') → l.IsChain (fun x y => cmdRank x ≤ cmdRank y)
  | [], _, _, _, _, _ => .nil
  | [_], _, _, _, _, _ => .singleton _
  | x :: y :: t, M, hg, hp, hxy, hno => by
    rw [List.isChain_cons_cons]
    obtain ⟨g1, g2, g3⟩ := hg
    refine ⟨pair_rank (M := M) ⟨g1, g2, trivial⟩ (hp x (by simp)) (hp y (by simp))
      (hxy y (by simp)) fun r hr => hno _ (hr.step_at [] t (by simp) rfl), ?_⟩
    exact chain_of_standard (y :: t) _ ⟨g2, g3⟩ (fun c hc => hp c (by simp [hc]))
      (fun c hc => hxy c (by simp [hc])) fun l' hs => hno _ (hs.cons x)

omit [DecidableEq Q] in
/-- A list without `N` whose adjacent commands are in rank order is in EMC form. -/
lemma emc_of_chain : ∀ l : List (Cmd Q), (∀ c ∈ l, ¬ IsPrep c) →
    l.IsChain (fun x y => cmdRank x ≤ cmdRank y) → EMC l
  | [], _, _ => ⟨[], [], [], rfl, by simp, by simp, by simp⟩
  | x :: t, hp, hc => by
    have htail : t.IsChain (fun x y => cmdRank x ≤ cmdRank y) := by
      cases t with
      | nil => exact .nil
      | cons z t' => exact (List.isChain_cons_cons.1 hc).2
    have hhead : ∀ y ∈ t.head?, cmdRank x ≤ cmdRank y := by
      intro y hy
      cases t with
      | nil => simp at hy
      | cons z t' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        exact (List.isChain_cons_cons.1 hc).1
    obtain ⟨es, ms, cs, ht, he, hm, hcs⟩ :=
      emc_of_chain t (fun c hc' => hp c (by simp [hc'])) htail
    have hE : ∀ e ∈ es, cmdRank e = 1 := fun e he' => by
      have := he e he'
      cases e <;> simp_all [IsEnt, cmdRank]
    have hM : ∀ e ∈ ms, cmdRank e = 2 := fun e he' => by
      have := hm e he'
      cases e <;> simp_all [IsMeas, cmdRank]
    cases x with
    | N i => exact (hp (.N i) (by simp) trivial).elim
    | E i j h =>
      refine ⟨.E i j h :: es, ms, cs, by simp [ht], ?_, hm, hcs⟩
      intro c hc'
      simp only [List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · simp [IsEnt]
      · exact he c hc'
    | M k p α s t =>
      rcases es with _ | ⟨e, es⟩
      · refine ⟨[], .M k p α s t :: ms, cs, by simp [ht], by simp, ?_, hcs⟩
        intro c hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · simp [IsMeas]
        · exact hm c hc'
      · exfalso
        have := hhead e (by simp [ht])
        rw [hE e (by simp)] at this
        simp [cmdRank] at this
    | X l r =>
      rcases es with _ | ⟨e, es⟩
      · rcases ms with _ | ⟨m, ms⟩
        · refine ⟨[], [], .X l r :: cs, by simp [ht], by simp, by simp, ?_⟩
          intro c hc'
          simp only [List.mem_cons] at hc'
          rcases hc' with rfl | hc'
          · simp [IsCorr]
          · exact hcs c hc'
        · exfalso
          have := hhead m (by simp [ht])
          rw [hM m (by simp)] at this
          simp [cmdRank] at this
      · exfalso
        have := hhead e (by simp [ht])
        rw [hE e (by simp)] at this
        simp [cmdRank] at this
    | Z l r =>
      rcases es with _ | ⟨e, es⟩
      · rcases ms with _ | ⟨m, ms⟩
        · refine ⟨[], [], .Z l r :: cs, by simp [ht], by simp, by simp, ?_⟩
          intro c hc'
          simp only [List.mem_cons] at hc'
          rcases hc' with rfl | hc'
          · simp [IsCorr]
          · exact hcs c hc'
        · exfalso
          have := hhead m (by simp [ht])
          rw [hM m (by simp)] at this
          simp [cmdRank] at this
      · exfalso
        have := hhead e (by simp [ht])
        rw [hE e (by simp)] at this
        simp [cmdRank] at this

/-- **The EMC form** (Theorem 3, second part). -/
theorem emcForm_of {P P' : Pattern Q} (hD : P.D1) (hN : NoPrep P) (hX : OnlyXY P)
    (h : RewritesStar P P') (hstd : Standard P') : EMC P'.cmds := by
  obtain ⟨-, hsteps⟩ := h.cmds
  have inv : ∀ l, ReflTransGen ListStep P.cmds l →
      Good ∅ l ∧ (∀ c ∈ l, ¬ IsPrep c) ∧ OnlyXYL l := by
    intro l hl
    induction hl with
    | refl => exact ⟨(d1_iff P).1 hD, hN, hX⟩
    | tail _ hs ih => exact ⟨listStep_good hs _ ih.1, listStep_noPrep hs ih.2.1,
        listStep_onlyXY hs ih.2.2⟩
  obtain ⟨hg, hp, hx⟩ := inv _ hsteps
  exact emc_of_chain _ hp (chain_of_standard _ ∅ hg hp hx fun l' hs =>
    hstd (withCmds P' l') ⟨rfl, rfl, rfl, hs⟩)

end QCertBench.STANDARD
