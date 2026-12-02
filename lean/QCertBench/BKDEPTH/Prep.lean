import QCertBench.BKDEPTH.Statement

/-!
# BKDEPTH: the preparation depth (proofs of `PrepLower` and `ClusterPrep4`)

* Schedules exist (one command per timestep), so `prepDepth` is attained (`exists_schedule`), and
  every schedule bounds it (`prepDepth_le`).
* **Lemma 3.1, lower half** (`prepLower`): the commands touching a qubit `v` are in different
  timesteps (two commands at one timestep act on disjoint qubits), and each edge of the
  entanglement graph at `v` comes from at least one of them.
* **The 2D cluster** (`clusterPrep4`): colour the edge `{a, a + e_i}` of `ℤ²` by `(i, a_i mod 2)`;
  two different edges of one colour share no site, so the four colours are four timesteps.
* For Theorem 4.1: schedules concatenate (`prepDepth_append`, `prepDepth_flatten`), and rewriting
  only permutes the entangling commands (`entPairs_perm_of_star`).
-/

namespace QCertBench.BKDEPTH

open QCertBench.PATTERN QCertBench.STANDARD QCertBench.OPENGRAPH QCertBench.CLUSTER

universe u

section General

variable {Q : Type*} [DecidableEq Q]

/-- Two qubit pairs act on disjoint qubits. -/
abbrev DisjPair (p q : Q × Q) : Prop :=
  Disjoint ({p.1, p.2} : Finset Q) {q.1, q.2}

lemma flatten_map_pure {α : Type*} (l : List α) : (l.map fun c => [c]).flatten = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

omit [DecidableEq Q] in
@[simp] lemma entOf_N (i : Q) : entOf (Cmd.N i) = none := rfl
omit [DecidableEq Q] in
@[simp] lemma entOf_E (i j : Q) (h : i ≠ j) : entOf (Cmd.E i j h) = some (i, j) := rfl
omit [DecidableEq Q] in
@[simp] lemma entOf_M (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q) :
    entOf (Cmd.M i p α s t) = none := rfl
omit [DecidableEq Q] in
@[simp] lemma entOf_X (i : Q) (s : Signal Q) : entOf (Cmd.X i s) = none := rfl
omit [DecidableEq Q] in
@[simp] lemma entOf_Z (i : Q) (s : Signal Q) : entOf (Cmd.Z i s) = none := rfl

omit [DecidableEq Q] in
@[simp] lemma edgeOf_N (i : Q) : edgeOf (Cmd.N i) = none := rfl
omit [DecidableEq Q] in
@[simp] lemma edgeOf_E (i j : Q) (h : i ≠ j) : edgeOf (Cmd.E i j h) = some s(i, j) := rfl
omit [DecidableEq Q] in
@[simp] lemma edgeOf_M (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q) :
    edgeOf (Cmd.M i p α s t) = none := rfl
omit [DecidableEq Q] in
@[simp] lemma edgeOf_X (i : Q) (s : Signal Q) : edgeOf (Cmd.X i s) = none := rfl
omit [DecidableEq Q] in
@[simp] lemma edgeOf_Z (i : Q) (s : Signal Q) : edgeOf (Cmd.Z i s) = none := rfl

omit [DecidableEq Q] in
lemma entPairs_append (l₁ l₂ : List (Cmd Q)) : entPairs (l₁ ++ l₂) = entPairs l₁ ++ entPairs l₂ :=
  List.filterMap_append

/-- One command per timestep is a schedule. -/
lemma trivial_schedule (l : List (Cmd Q)) :
    IsPrepSchedule l ((entPairs l).map fun p => [p]) := by
  refine ⟨by rw [flatten_map_pure], ?_⟩
  intro L hL
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hL
  exact List.pairwise_singleton _ _

lemma exists_schedule (l : List (Cmd Q)) :
    ∃ steps, IsPrepSchedule l steps ∧ steps.length = prepDepth l :=
  Nat.sInf_mem (s := {m | ∃ steps, IsPrepSchedule l steps ∧ steps.length = m})
    ⟨_, ⟨_, trivial_schedule l, rfl⟩⟩

lemma prepDepth_le {l : List (Cmd Q)} {steps : List (List (Q × Q))}
    (h : IsPrepSchedule l steps) : prepDepth l ≤ steps.length :=
  Nat.sInf_le ⟨steps, h, rfl⟩

/-! ## Lemma 3.1, the lower half -/

/-- A list with no two related elements and pairwise related elements has at most one element. -/
lemma length_le_one_of_pairwise {α : Type*} {R : α → α → Prop} {l : List α} (h : l.Pairwise R)
    (hn : ∀ x ∈ l, ∀ y ∈ l, ¬ R x y) : l.length ≤ 1 := by
  match l, h with
  | [], _ => simp
  | [_], _ => simp
  | a :: b :: _, h =>
    exact absurd (List.rel_of_pairwise_cons h (by simp)) (hn a (by simp) b (by simp))

omit [DecidableEq Q] in
lemma filterMap_edgeOf (l : List (Cmd Q)) :
    l.filterMap edgeOf = (entPairs l).map fun p => s(p.1, p.2) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.filterMap_cons, entPairs, List.filterMap_cons]
    cases c <;> simp [entPairs] at ih ⊢ <;> exact ih

/-- The pairs touching `v`. -/
def touching (v : Q) (l : List (Q × Q)) : List (Q × Q) :=
  l.filter fun p => v = p.1 ∨ v = p.2

lemma entDegree_le_touching (l : List (Cmd Q)) (v : Q) :
    entDegree l v ≤ (touching v (entPairs l)).length := by
  unfold entDegree edgesIn
  rw [filterMap_edgeOf]
  have : ((((entPairs l).map fun p => s(p.1, p.2)).toFinset).filter fun e => v ∈ e) =
      ((touching v (entPairs l)).map fun p => s(p.1, p.2)).toFinset := by
    ext e
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, touching, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hv⟩
      exact ⟨p, ⟨hp, by simpa [Sym2.mem_iff] using hv⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hv⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, by simpa [Sym2.mem_iff] using hv⟩
  rw [this]
  exact (List.toFinset_card_le _).trans (by simp)

lemma touching_length_le {l : List (Cmd Q)} {steps : List (List (Q × Q))}
    (h : IsPrepSchedule l steps) (v : Q) : (touching v (entPairs l)).length ≤ steps.length := by
  have hp : (touching v steps.flatten).length = (touching v (entPairs l)).length := by
    unfold touching
    exact (h.1.filter _).length_eq
  rw [← hp, touching, List.filter_flatten, List.length_flatten, List.map_map]
  refine (List.sum_le_length_nsmul _ 1 ?_).trans (by simp)
  intro x hx
  obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hx
  apply length_le_one_of_pairwise ((h.2 L hL).filter _)
  intro x hx y hy hxy
  simp only [List.mem_filter, decide_eq_true_eq] at hx hy
  have hx' : v ∈ ({x.1, x.2} : Finset Q) := by rcases hx.2 with h | h <;> simp [h]
  have hy' : v ∈ ({y.1, y.2} : Finset Q) := by rcases hy.2 with h | h <;> simp [h]
  exact Finset.disjoint_left.1 hxy hx' hy'

/-- **BK09 Lemma 3.1, the lower half.** -/
theorem prepLower : PrepLower.{u} := by
  intro Q _ l v
  obtain ⟨steps, hs, hlen⟩ := exists_schedule l
  rw [← hlen]
  exact (entDegree_le_touching l v).trans (touching_length_le hs v)

/-! ## Schedules concatenate; rewriting permutes the entangling commands -/

lemma prepDepth_append (l₁ l₂ : List (Cmd Q)) :
    prepDepth (l₁ ++ l₂) ≤ prepDepth l₁ + prepDepth l₂ := by
  obtain ⟨s₁, h₁, e₁⟩ := exists_schedule l₁
  obtain ⟨s₂, h₂, e₂⟩ := exists_schedule l₂
  have : IsPrepSchedule (l₁ ++ l₂) (s₁ ++ s₂) := by
    refine ⟨?_, ?_⟩
    · rw [List.flatten_append, entPairs_append]
      exact h₁.1.append h₂.1
    · intro L hL
      rcases List.mem_append.1 hL with hL | hL
      · exact h₁.2 L hL
      · exact h₂.2 L hL
  calc prepDepth (l₁ ++ l₂) ≤ (s₁ ++ s₂).length := prepDepth_le this
    _ = _ := by rw [List.length_append, e₁, e₂]

lemma prepDepth_nil : prepDepth ([] : List (Cmd Q)) = 0 :=
  Nat.eq_zero_of_le_zero (prepDepth_le (steps := []) ⟨by simp [entPairs], by simp⟩)

lemma prepDepth_flatten (parts : List (List (Cmd Q))) :
    prepDepth parts.flatten ≤ (parts.map prepDepth).sum := by
  induction parts with
  | nil => simp [prepDepth_nil]
  | cons s parts ih =>
    rw [List.flatten_cons, List.map_cons, List.sum_cons]
    exact (prepDepth_append _ _).trans (by omega)

lemma prepDepth_le_of_perm {l l' : List (Cmd Q)} (h : (entPairs l).Perm (entPairs l')) :
    prepDepth l' ≤ prepDepth l := by
  obtain ⟨s, hs, e⟩ := exists_schedule l
  rw [← e]
  exact prepDepth_le ⟨hs.1.trans h, hs.2⟩

omit [DecidableEq Q] in
lemma entOf_eq_none_of_not_ent {c : Cmd Q} (h : ¬ IsEnt c) : entOf c = none := by
  cases c <;> simp_all [IsEnt]

omit [DecidableEq Q] in
lemma entOf_eq_none_of_corr {c : Cmd Q} (h : IsCorr c) : entOf c = none := by
  cases c <;> simp_all [IsCorr]

lemma entPairs_rule {lhs rhs : List (Cmd Q)} (h : Rule lhs rhs) :
    (entPairs lhs).Perm (entPairs rhs) := by
  cases h with
  | ex₁ => simp [entPairs, List.filterMap_cons]
  | ex₂ => simp [entPairs, List.filterMap_cons]
  | ez₁ => simp [entPairs, List.filterMap_cons]
  | ez₂ => simp [entPairs, List.filterMap_cons]
  | mx => simp [entPairs, List.filterMap_cons]
  | mz => simp [entPairs, List.filterMap_cons]
  | commE a i j h ha hd =>
    simp [entPairs, entOf_eq_none_of_not_ent ha]
  | commC c a hc ha hd =>
    simp only [entPairs, List.filterMap_cons, entOf_eq_none_of_corr hc, List.filterMap_nil]
    cases entOf a <;> simp

lemma entPairs_step {l l' : List (Cmd Q)} (h : ListStep l l') :
    (entPairs l).Perm (entPairs l') := by
  obtain ⟨pre, lhs, rhs, post, hr, rfl, rfl⟩ := h
  simp only [entPairs_append]
  exact ((entPairs_rule hr).append_left _).append_right _

lemma entPairs_perm_of_star {P P' : Pattern Q} (h : RewritesStar P P') :
    (entPairs P.cmds).Perm (entPairs P'.cmds) := by
  induction h with
  | refl => exact List.Perm.refl _
  | tail _ hs ih => exact ih.trans (entPairs_step hs.2.2.2)

end General

/-! ## The 2D cluster in depth 4 -/

section Cluster

/-- The step `e_i` of `ℤ²`. -/
abbrev unitVec (i : Fin 2) : Site 2 :=
  Pi.single i 1

lemma mem_gamma_two {v : Site 2} : v ∈ gamma 2 ↔ v = unitVec 0 ∨ v = unitVec 1 := by
  simp only [gamma, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two, unitVec]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-- The lower end of a lattice edge (`a` for `{a, a + e_i}`). -/
def lowEnd (p : Site 2 × Site 2) : Site 2 :=
  if p.2 - p.1 ∈ gamma 2 then p.1 else p.2

/-- The upper end of a lattice edge (`a + e_i` for `{a, a + e_i}`). -/
def highEnd (p : Site 2 × Site 2) : Site 2 :=
  if p.2 - p.1 ∈ gamma 2 then p.2 else p.1

/-- The direction `i` of a lattice edge. -/
def edgeDir (p : Site 2 × Site 2) : Fin 2 :=
  if highEnd p - lowEnd p = unitVec 0 then 0 else 1

/-- The colour of a lattice edge: its direction and the parity of the lower end along it. -/
def edgeColour (p : Site 2 × Site 2) : Fin 2 × ℤ :=
  (edgeDir p, lowEnd p (edgeDir p) % 2)

lemma high_eq (p : Site 2 × Site 2) (hp : (lattice 2).Adj p.1 p.2) :
    highEnd p = lowEnd p + unitVec (edgeDir p) := by
  have hd : highEnd p - lowEnd p = unitVec (edgeDir p) := by
    have hg : highEnd p - lowEnd p ∈ gamma 2 := by
      rw [lattice, SimpleGraph.fromRel_adj] at hp
      unfold highEnd lowEnd
      split_ifs with h
      · exact h
      · exact hp.2.resolve_left h
    unfold edgeDir
    split_ifs with h
    · exact h
    · exact (mem_gamma_two.1 hg).resolve_left h
  rw [← hd]
  abel

lemma pair_eq (p : Site 2 × Site 2) : ({p.1, p.2} : Finset (Site 2)) = {lowEnd p, highEnd p} := by
  unfold lowEnd highEnd
  split_ifs
  · rfl
  · exact Finset.pair_comm _ _

lemma sym_eq (p : Site 2 × Site 2) : s(p.1, p.2) = s(lowEnd p, highEnd p) := by
  unfold lowEnd highEnd
  split_ifs
  · rfl
  · exact Sym2.eq_swap

/-- **Two different lattice edges of one colour share no site.** -/
lemma disj_of_colour {p q : Site 2 × Site 2} (hp : (lattice 2).Adj p.1 p.2)
    (hq : (lattice 2).Adj q.1 q.2) (hne : s(p.1, p.2) ≠ s(q.1, q.2))
    (hc : edgeColour p = edgeColour q) : DisjPair p q := by
  simp only [edgeColour, Prod.mk.injEq] at hc
  obtain ⟨hd, hpar⟩ := hc
  rw [DisjPair, pair_eq p, pair_eq q, high_eq p hp, high_eq q hq]
  rw [sym_eq p, sym_eq q, high_eq p hp, high_eq q hq] at hne
  rw [← hd] at hpar hne ⊢
  generalize edgeDir p = i at hpar hne ⊢
  generalize lowEnd p = a at hpar hne ⊢
  generalize lowEnd q = b at hpar hne ⊢
  have hab : a ≠ b := by
    intro h
    rw [h] at hne
    exact hne rfl
  have key : ∀ x y : Site 2, x = y + unitVec i → x i % 2 ≠ y i % 2 := by
    intro x y h
    have : x i = y i + 1 := by rw [h]; simp
    omega
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
  rcases hx with rfl | rfl <;> rcases hx' with h | h
  · exact hab h
  · exact key _ _ h hpar
  · exact key _ _ h.symm hpar.symm
  · exact hab (add_right_cancel h)

lemma colour_cases (p : Site 2 × Site 2) :
    edgeColour p ∈ [((0 : Fin 2), (0 : ℤ)), (0, 1), (1, 0), (1, 1)] := by
  unfold edgeColour
  have h := Int.emod_two_eq_zero_or_one (lowEnd p (edgeDir p))
  have hd : edgeDir p = 0 ∨ edgeDir p = 1 := by
    unfold edgeDir
    split_ifs <;> simp
  rcases hd with hd | hd <;> rw [hd] at h ⊢ <;> rcases h with h | h <;> simp [h]

lemma count_filter_eq {α : Type*} [DecidableEq α] (x : α) (p : α → Bool) (l : List α) :
    List.count x (l.filter p) = if p x then List.count x l else 0 := by
  split_ifs with h
  · exact List.count_filter h
  · exact List.count_eq_zero.2 fun hx => h (List.mem_filter.1 hx).2

/-- The timesteps of a list of lattice edges, one per colour. -/
def colourSteps (l : List (Site 2 × Site 2)) : List (List (Site 2 × Site 2)) :=
  [((0 : Fin 2), (0 : ℤ)), (0, 1), (1, 0), (1, 1)].map fun k => l.filter fun p => edgeColour p = k

lemma colourSteps_perm (l : List (Site 2 × Site 2)) : (colourSteps l).flatten.Perm l := by
  rw [List.perm_iff_count]
  intro x
  simp only [colourSteps, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.count_append, count_filter_eq]
  have h := colour_cases x
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h <;> simp [h]

/-- **The 2D cluster in depth 4.** -/
theorem clusterPrep4 : ClusterPrep4 := by
  intro l hadj hnd
  refine (prepDepth_le (steps := colourSteps (entPairs l)) ⟨colourSteps_perm _, ?_⟩).trans
    (by simp [colourSteps])
  intro L hL
  simp only [colourSteps, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hL
  obtain ⟨k, -, rfl⟩ := hL
  have hpw : (entPairs l).Pairwise fun p q => s(p.1, p.2) ≠ s(q.1, q.2) :=
    List.pairwise_map.1 hnd
  refine List.Pairwise.imp_of_mem ?_ (hpw.filter _)
  intro p q hp hq hne
  simp only [List.mem_filter, decide_eq_true_eq] at hp hq
  exact disj_of_colour (hadj p hp.1) (hadj q hq.1) hne (hp.2.trans hq.2.symm)

end Cluster

end QCertBench.BKDEPTH
