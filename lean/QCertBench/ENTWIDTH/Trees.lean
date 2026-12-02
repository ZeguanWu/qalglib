import QCertBench.ENTWIDTH.Defs

/-!
# ENTWIDTH: pruning and growing subcubic trees

* `restrict`: the tree on a set `A` of leaves (given as `e : Fin n ↪ Fin N`, relabelled to `Fin n`) obtained by deleting
  the other leaves and smoothing the vertices of degree 2. Every edge cut of the pruned tree is the trace on `A` of an
  edge cut of the original (`exists_restrict`); this is the tree surgery behind VDMB07's "`E_wd(|ψ⟩|0⟩) = E_wd(|ψ⟩)`"
  in the direction `E_wd(|ψ⟩) ≤ E_wd(|ψ⟩|0⟩)`.
* `grow`: a new leaf `N + 1` attached in the middle of the edge `e₀`; its edge cuts, traced on the old leaves, are the
  old ones and `∅` (`cuts_grow`), for the other direction.
-/

namespace QCertBench.ENTWIDTH

noncomputable section

namespace BTree

variable {α β : Type}

/-- The root and the subtrees below it. -/
def subtrees (t : BTree α) : List (BTree α) := t :: t.lower

lemma lower_node (l r : BTree α) : (node l r).lower = (l :: l.lower) ++ (r :: r.lower) := rfl

lemma leaves_ne_nil : ∀ t : BTree α, t.leaves ≠ []
  | .leaf _ => by simp [leaves]
  | .node l _ => by simp [leaves, leaves_ne_nil l]

/-- Relabel the leaves. -/
def map (f : α → β) : BTree α → BTree β
  | .leaf a => .leaf (f a)
  | .node l r => .node (l.map f) (r.map f)

lemma leaves_map (f : α → β) : ∀ t : BTree α, (t.map f).leaves = t.leaves.map f
  | .leaf _ => rfl
  | .node l r => by simp [map, leaves, leaves_map f l, leaves_map f r]

lemma lower_map (f : α → β) : ∀ t : BTree α, (t.map f).lower = t.lower.map (map f)
  | .leaf _ => rfl
  | .node l r => by simp [map, lower, lower_map f l, lower_map f r]

/-- **Pruning**: keep the leaves `a` with `g a = some b`, relabelled `b`, delete the others, and smooth the vertices
left with one child; `none` when no leaf is kept. -/
def prune (g : α → Option β) : BTree α → Option (BTree β)
  | .leaf a => (g a).map .leaf
  | .node l r =>
    match prune g l, prune g r with
    | some l', some r' => some (.node l' r')
    | some l', none => some l'
    | none, some r' => some r'
    | none, none => none

/-- The leaves of an optional tree. -/
def oleaves : Option (BTree α) → List α
  | none => []
  | some t => t.leaves

lemma oleaves_prune (g : α → Option β) : ∀ t : BTree α, oleaves (t.prune g) = t.leaves.filterMap g
  | .leaf a => by cases h : g a <;> simp [prune, oleaves, leaves, h]
  | .node l r => by
    have hl := oleaves_prune g l
    have hr := oleaves_prune g r
    simp only [prune, leaves, List.filterMap_append]
    cases hpl : prune g l <;> cases hpr : prune g r <;>
      simp_all [oleaves, leaves]

/-- The subtrees of an optional tree. -/
def osubtrees : Option (BTree α) → List (BTree α)
  | none => []
  | some t => t.subtrees

/-- Every subtree of the pruned tree is the pruning of a subtree, and the root comes from the root. -/
lemma prune_root (g : α → Option β) (t : BTree α) (t' : BTree β) (h : t.prune g = some t') :
    t'.leaves = t.leaves.filterMap g := by
  have := oleaves_prune g t
  rwa [h] at this

/-- **The vertices below the root of the pruned tree come from vertices below the root**: for every `s'` in
`(prune t).lower` there is `s ∈ t.lower` with `s'.leaves = s.leaves.filterMap g`. -/
lemma prune_lower (g : α → Option β) :
    ∀ (t : BTree α) (t' : BTree β), t.prune g = some t' →
      ∀ s' ∈ t'.lower, ∃ s ∈ t.lower, s'.leaves = s.leaves.filterMap g
  | .leaf a, t', h, s', hs' => by
    cases hg : g a <;> simp [prune, hg] at h
    subst h
    simp [lower] at hs'
  | .node l r, t', h, s', hs' => by
    have IHl := prune_lower g l
    have IHr := prune_lower g r
    simp only [prune] at h
    cases hpl : prune g l with
    | none =>
      cases hpr : prune g r with
      | none => simp [hpl, hpr] at h
      | some r' =>
        simp only [hpl, hpr, Option.some.injEq] at h
        subst h
        obtain ⟨s, hs, e⟩ := IHr r' hpr s' hs'
        exact ⟨s, by simp [lower_node, hs], e⟩
    | some l' =>
      cases hpr : prune g r with
      | none =>
        simp only [hpl, hpr, Option.some.injEq] at h
        subst h
        obtain ⟨s, hs, e⟩ := IHl l' hpl s' hs'
        exact ⟨s, by simp [lower_node, hs], e⟩
      | some r' =>
        simp only [hpl, hpr, Option.some.injEq] at h
        subst h
        simp only [lower_node, List.mem_append, List.mem_cons] at hs'
        rcases hs' with (rfl | hs') | (rfl | hs')
        · exact ⟨l, by simp [lower_node], prune_root g l _ hpl⟩
        · obtain ⟨s, hs, e⟩ := IHl l' hpl s' hs'
          exact ⟨s, by simp [lower_node, hs], e⟩
        · exact ⟨r, by simp [lower_node], prune_root g r _ hpr⟩
        · obtain ⟨s, hs, e⟩ := IHr r' hpr s' hs'
          exact ⟨s, by simp [lower_node, hs], e⟩

end BTree

namespace SubcubicTree

variable {V : Type} [DecidableEq V]

lemma mem_cuts {T : SubcubicTree V} {C : Finset V} :
    C ∈ T.cuts ↔ C = T.left.leaves.toFinset ∨ ∃ s ∈ T.left.lower ++ T.right.lower, C = s.leaves.toFinset := by
  simp only [cuts, Finset.mem_insert, List.mem_toFinset, List.mem_map]
  constructor
  · rintro (h | ⟨s, hs, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, rfl⟩
  · rintro (h | ⟨s, hs, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, rfl⟩

lemma le_maxCut (T : SubcubicTree V) (f : Finset V → ℝ) {C : Finset V} (hC : C ∈ T.cuts) :
    f C ≤ T.maxCut f :=
  Finset.le_sup' f hC

lemma maxCut_le (T : SubcubicTree V) (f : Finset V → ℝ) {c : ℝ} (h : ∀ C ∈ T.cuts, f C ≤ c) :
    T.maxCut f ≤ c :=
  Finset.sup'_le _ _ h

lemma maxCut_mono (T : SubcubicTree V) {f g : Finset V → ℝ} (h : ∀ C ∈ T.cuts, f C ≤ g C) :
    T.maxCut f ≤ T.maxCut g :=
  maxCut_le T f fun C hC => (h C hC).trans (le_maxCut T g hC)

end SubcubicTree

/-! ## Restricting to a set of leaves -/

section Restrict

variable {n N : ℕ} (e : Fin n ↪ Fin N)

/-- The inverse of `e` on its image. -/
def inv (a : Fin N) : Option (Fin n) :=
  if h : ∃ i, e i = a then some h.choose else none

lemma inv_eq_some {a : Fin N} {i : Fin n} : inv e a = some i ↔ e i = a := by
  unfold inv
  constructor
  · intro h
    split_ifs at h with hex
    · cases h
      exact hex.choose_spec
  · rintro rfl
    split
    · rename_i hex
      exact congrArg some (e.injective hex.choose_spec)
    · rename_i hex
      exact absurd ⟨i, rfl⟩ hex

lemma inv_e (i : Fin n) : inv e (e i) = some i := (inv_eq_some e).2 rfl

lemma mem_filterMap_inv {l : List (Fin N)} {i : Fin n} : i ∈ l.filterMap (inv e) ↔ e i ∈ l := by
  constructor
  · intro h
    obtain ⟨a, ha, h⟩ := List.mem_filterMap.1 h
    rw [inv_eq_some] at h
    exact h ▸ ha
  · intro h
    exact List.mem_filterMap.2 ⟨_, h, inv_e e i⟩

lemma nodup_filterMap_inv {l : List (Fin N)} (h : l.Nodup) : (l.filterMap (inv e)).Nodup :=
  h.filterMap fun a a' i hi hi' => by
    rw [Option.mem_def, inv_eq_some] at hi hi'
    rw [← hi, ← hi']

lemma toFinset_filterMap_inv (l : List (Fin N)) :
    (l.filterMap (inv e)).toFinset = l.toFinset.preimage e e.injective.injOn := by
  ext i
  rw [List.mem_toFinset, mem_filterMap_inv, Finset.mem_preimage, List.mem_toFinset]

/-- **Pruning a subcubic tree to the leaves `e(Fin n)`, relabelled by `e`** (`n ≥ 2`): every edge cut of the pruned
tree is the trace `X ∩ e(Fin n)` (pulled back by `e`) of an edge cut `X` of the original tree. -/
theorem exists_restrict (T : SubcubicTree (Fin N)) (hn : 2 ≤ n) :
    ∃ T' : SubcubicTree (Fin n), ∀ C ∈ T'.cuts, ∃ X ∈ T.cuts, C = X.preimage e e.injective.injOn := by
  classical
  have hall : List.Perm ((T.left.leaves ++ T.right.leaves).filterMap (inv e)) (List.finRange n) := by
    rw [List.perm_ext_iff_of_nodup (nodup_filterMap_inv e T.nodup) (List.nodup_finRange n)]
    intro i
    simp only [List.mem_finRange, iff_true]
    rw [mem_filterMap_inv]
    exact T.complete (e i)
  have hlen : ((T.left.leaves ++ T.right.leaves).filterMap (inv e)).length = n := by
    rw [hall.length_eq, List.length_finRange]
  have hnodup := nodup_filterMap_inv e T.nodup
  have hcomp : ∀ i, i ∈ (T.left.leaves ++ T.right.leaves).filterMap (inv e) := fun i => by
    rw [mem_filterMap_inv]
    exact T.complete (e i)
  -- the cuts of `T` that a pruned subtree can come from
  have hL : ∀ s ∈ T.left.lower, s.leaves.toFinset ∈ T.cuts := fun s hs =>
    SubcubicTree.mem_cuts.2 (Or.inr ⟨s, List.mem_append_left _ hs, rfl⟩)
  have hR : ∀ s ∈ T.right.lower, s.leaves.toFinset ∈ T.cuts := fun s hs =>
    SubcubicTree.mem_cuts.2 (Or.inr ⟨s, List.mem_append_right _ hs, rfl⟩)
  have hroot : T.left.leaves.toFinset ∈ T.cuts := SubcubicTree.mem_cuts.2 (Or.inl rfl)
  have pull : ∀ (s : BTree (Fin N)) (s' : BTree (Fin n)), s'.leaves = s.leaves.filterMap (inv e) →
      s'.leaves.toFinset = s.leaves.toFinset.preimage e e.injective.injOn := fun s s' h => by
    rw [h, toFinset_filterMap_inv]
  rw [List.filterMap_append] at hlen hnodup hcomp
  cases hl : T.left.prune (inv e) with
  | none =>
    have hl0 : T.left.leaves.filterMap (inv e) = [] := by
      have := BTree.oleaves_prune (inv e) T.left
      rw [hl] at this
      exact this.symm
    cases hr : T.right.prune (inv e) with
    | none =>
      have hr0 : T.right.leaves.filterMap (inv e) = [] := by
        have := BTree.oleaves_prune (inv e) T.right
        rw [hr] at this
        exact this.symm
      rw [hl0, hr0] at hlen
      simp at hlen
      omega
    | some r' =>
      have hr' := BTree.prune_root (inv e) T.right r' hr
      cases r' with
      | leaf b =>
        rw [hl0, List.nil_append, ← hr'] at hlen
        simp [BTree.leaves] at hlen
        omega
      | node a b =>
        refine ⟨⟨a, b, ?_, ?_⟩, ?_⟩
        · rw [hl0, List.nil_append, ← hr'] at hnodup
          exact hnodup
        · intro i
          have := hcomp i
          rwa [hl0, List.nil_append, ← hr'] at this
        · intro C hC
          rcases SubcubicTree.mem_cuts.1 hC with rfl | ⟨s', hs', rfl⟩
          · obtain ⟨s, hs, hs2⟩ := BTree.prune_lower (inv e) T.right _ hr a
              (by simp [BTree.lower_node])
            exact ⟨_, hR s hs, pull s a hs2⟩
          · obtain ⟨s, hs, hs2⟩ := BTree.prune_lower (inv e) T.right _ hr s'
              (by simp only [List.mem_append] at hs'; simp only [BTree.lower_node, List.mem_append, List.mem_cons]; tauto)
            exact ⟨_, hR s hs, pull s s' hs2⟩
  | some l' =>
    have hl' := BTree.prune_root (inv e) T.left l' hl
    cases hr : T.right.prune (inv e) with
    | none =>
      have hr0 : T.right.leaves.filterMap (inv e) = [] := by
        have := BTree.oleaves_prune (inv e) T.right
        rw [hr] at this
        exact this.symm
      cases l' with
      | leaf b =>
        rw [hr0, List.append_nil, ← hl'] at hlen
        simp [BTree.leaves] at hlen
        omega
      | node a b =>
        refine ⟨⟨a, b, ?_, ?_⟩, ?_⟩
        · rw [hr0, List.append_nil, ← hl'] at hnodup
          exact hnodup
        · intro i
          have := hcomp i
          rwa [hr0, List.append_nil, ← hl'] at this
        · intro C hC
          rcases SubcubicTree.mem_cuts.1 hC with rfl | ⟨s', hs', rfl⟩
          · obtain ⟨s, hs, hs2⟩ := BTree.prune_lower (inv e) T.left _ hl a
              (by simp [BTree.lower_node])
            exact ⟨_, hL s hs, pull s a hs2⟩
          · obtain ⟨s, hs, hs2⟩ := BTree.prune_lower (inv e) T.left _ hl s'
              (by simp only [List.mem_append] at hs'; simp only [BTree.lower_node, List.mem_append, List.mem_cons]; tauto)
            exact ⟨_, hL s hs, pull s s' hs2⟩
    | some r' =>
      have hr' := BTree.prune_root (inv e) T.right r' hr
      refine ⟨⟨l', r', ?_, ?_⟩, ?_⟩
      · rw [hl', hr']
        exact hnodup
      · intro i
        rw [hl', hr']
        exact hcomp i
      · intro C hC
        rcases SubcubicTree.mem_cuts.1 hC with rfl | ⟨s', hs', rfl⟩
        · exact ⟨_, hroot, pull _ _ hl'⟩
        · rcases List.mem_append.1 hs' with hs' | hs'
          · obtain ⟨s, hs, hs2⟩ := BTree.prune_lower (inv e) T.left _ hl s' hs'
            exact ⟨_, hL s hs, pull s s' hs2⟩
          · obtain ⟨s, hs, hs2⟩ := BTree.prune_lower (inv e) T.right _ hr s' hs'
            exact ⟨_, hR s hs, pull s s' hs2⟩

end Restrict

/-! ## Growing a leaf -/

section Grow

variable {N : ℕ}

/-- **A new leaf `N + 1`** (`Fin.last N`) attached to a new vertex in the middle of the edge `e₀`; the old leaves keep
their labels (`Fin.castSucc`). -/
def grow (T : SubcubicTree (Fin N)) : SubcubicTree (Fin (N + 1)) where
  left := .node (T.left.map Fin.castSucc) (.leaf (Fin.last N))
  right := T.right.map Fin.castSucc
  nodup := by
    have h : ((T.left.leaves ++ T.right.leaves).map Fin.castSucc).Nodup :=
      T.nodup.map (Fin.castSucc_injective _)
    simp only [BTree.leaves, BTree.leaves_map]
    rw [List.append_assoc, List.singleton_append, List.nodup_middle, List.nodup_cons, ← List.map_append]
    refine ⟨?_, h⟩
    simp only [List.mem_map, not_exists, not_and]
    intro x _ hx
    exact Fin.castSucc_ne_last x hx
  complete := by
    intro v
    simp only [BTree.leaves, BTree.leaves_map, List.mem_append, List.mem_map, List.mem_singleton]
    rcases Fin.eq_castSucc_or_eq_last v with ⟨w, rfl⟩ | rfl
    · rcases List.mem_append.1 (T.complete w) with h | h
      · exact Or.inl (Or.inl ⟨w, h, rfl⟩)
      · exact Or.inr ⟨w, h, rfl⟩
    · exact Or.inl (Or.inr rfl)

/-- **The cuts of the grown tree, traced on the old leaves**: each is a cut of the old tree, or `∅` (the edge of the
new leaf). -/
theorem cuts_grow (T : SubcubicTree (Fin N)) (C : Finset (Fin (N + 1))) (hC : C ∈ (grow T).cuts) :
    C.preimage Fin.castSucc (Fin.castSucc_injective _).injOn ∈ T.cuts ∨
      C.preimage Fin.castSucc (Fin.castSucc_injective _).injOn = ∅ := by
  have pre : ∀ s : BTree (Fin N),
      (s.map Fin.castSucc).leaves.toFinset.preimage Fin.castSucc (Fin.castSucc_injective _).injOn =
        s.leaves.toFinset := fun s => by
    ext x
    simp [BTree.leaves_map]
  rcases SubcubicTree.mem_cuts.1 hC with rfl | ⟨s', hs', rfl⟩
  · left
    have : ((grow T).left.leaves.toFinset).preimage Fin.castSucc (Fin.castSucc_injective _).injOn =
        T.left.leaves.toFinset := by
      ext x
      simp [grow, BTree.leaves, BTree.leaves_map, Fin.castSucc_ne_last]
    rw [this]
    exact SubcubicTree.mem_cuts.2 (Or.inl rfl)
  · simp only [grow, BTree.lower_node, BTree.lower_map, BTree.lower, List.mem_append, List.mem_cons,
      List.mem_map, List.not_mem_nil, or_false] at hs'
    rcases hs' with ((rfl | ⟨s, hs, rfl⟩) | rfl) | ⟨s, hs, rfl⟩
    · left
      rw [pre]
      exact SubcubicTree.mem_cuts.2 (Or.inl rfl)
    · left
      rw [pre]
      exact SubcubicTree.mem_cuts.2 (Or.inr ⟨s, List.mem_append_left _ hs, rfl⟩)
    · right
      ext x
      simp [BTree.leaves, Fin.castSucc_ne_last]
    · left
      rw [pre]
      exact SubcubicTree.mem_cuts.2 (Or.inr ⟨s, List.mem_append_right _ hs, rfl⟩)

end Grow

/-! ## Few leaves -/

lemma two_le_card_of_tree {V : Type} [Fintype V] [DecidableEq V] (T : SubcubicTree V) : 2 ≤ Fintype.card V := by
  have h := T.nodup
  have hl := BTree.leaves_ne_nil T.left
  have hr := BTree.leaves_ne_nil T.right
  have hlen : 2 ≤ (T.left.leaves ++ T.right.leaves).length := by
    rw [List.length_append]
    have := List.length_pos_of_ne_nil hl
    have := List.length_pos_of_ne_nil hr
    omega
  calc 2 ≤ (T.left.leaves ++ T.right.leaves).length := hlen
    _ = (T.left.leaves ++ T.right.leaves).toFinset.card := (List.toFinset_card_of_nodup h).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- A tree on two leaves: the edge `e₀` between them. -/
def twoLeaves {V : Type} (a b : V) (hab : a ≠ b) (hV : ∀ v, v = a ∨ v = b) : SubcubicTree V where
  left := .leaf a
  right := .leaf b
  nodup := by simp [BTree.leaves, hab]
  complete := fun v => by simpa [BTree.leaves] using hV v

end

end QCertBench.ENTWIDTH
