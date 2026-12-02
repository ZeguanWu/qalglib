import QCertBench.BKDEPTH.Levels

/-!
# BKDEPTH: BK09 Theorem 4.1 (proof of `Standardization`)

For every cut of the valid pattern `P` into consecutive standard parts:
* **Quantum depth.** The levels of the cut (`levels`) satisfy the invariant of `Inv.lean`. Every
  rewrite step keeps it (`levelInv_star`), so the arcs of `P′` go up from level to level. A path of
  `P′` therefore has strictly increasing levels in `1, …, N`, where `N` is the sum of the parts'
  quantum depths (`qdepth_le_of_levels`).
* **Preparation depth.** Rewriting only permutes the entangling commands (`entPairs_perm_of_star`),
  and schedules of the parts concatenate (`prepDepth_flatten`).

Adding the two bounds gives `stdDepth P′ ≤` the sum of the parts' depths, for every cut, hence
`≤ wildDepth P`.
-/

namespace QCertBench.BKDEPTH

open QCertBench.PATTERN QCertBench.STANDARD QCertBench.SIGNALSHIFT

universe u

variable {Q : Type*} [DecidableEq Q]

lemma V_of_star {P P' : Pattern Q} (h : RewritesStar P P') : P'.V = P.V := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [hs.1, ih]

omit [DecidableEq Q] in
/-- A chain of strictly increasing levels in `1, …, N` has at most `N` vertices. -/
lemma length_le_of_levels {H : Q → ℕ} {N : ℕ} {π : List Q} (hc : π.IsChain fun a b => H a < H b)
    (hb : ∀ v ∈ π, 1 ≤ H v ∧ H v ≤ N) : π.length ≤ N := by
  have hm : (π.map H).IsChain (· < ·) := List.isChain_map_of_isChain H (fun _ _ h => h) hc
  have hnd : (π.map H).Nodup := (List.isChain_iff_pairwise.1 hm).imp ne_of_lt
  have hsub : (π.map H).toFinset ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    exact Finset.mem_Icc.2 (hb v hv)
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map, Nat.card_Icc] at this
  omega

/-- **Levels bound the quantum depth**: if every arc goes up and the levels on `V` lie in
`1, …, N`, every path has at most `N` vertices. -/
lemma qdepth_le_of_levels {P : Pattern Q} {H : Q → ℕ} {N : ℕ} (hA : ArcsUp ∅ H P.cmds)
    (hb : ∀ v ∈ P.V, 1 ≤ H v ∧ H v ≤ N) : qdepth P ≤ N := by
  by_cases hne : {n | ∃ π, IsPath P π ∧ π.length = n}.Nonempty
  · refine csSup_le hne ?_
    rintro n ⟨π, hπ, rfl⟩
    refine length_le_of_levels (hπ.2.2.2.imp ?_) fun v hv => hb v (hπ.2.2.1 v hv)
    rintro a b ⟨c, hc, ht, ha⟩
    exact hA c hc b ht a ha (Finset.notMem_empty a)
  · rw [qdepth, Set.not_nonempty_iff_eq_empty.1 hne, csSup_empty]
    exact Nat.zero_le _

/-- A pattern with no preparation command can be cut into standard parts (one command each). -/
lemma cut_set_nonempty (P : Pattern Q) (hP : NoPrep P) :
    {d | ∃ parts : List (List (Cmd Q)), parts ≠ [] ∧ parts.flatten = P.cmds ∧
      (∀ s ∈ parts, EMC s) ∧ d = (parts.map (partDepth P.V)).sum}.Nonempty := by
  by_cases h : P.cmds = []
  · refine ⟨_, [[]], by simp, by simp [h], ?_, rfl⟩
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact ⟨[], [], [], rfl, by simp, by simp, by simp⟩
  · refine ⟨_, P.cmds.map (fun c => [c]), by simpa using h, flatten_map_pure _, ?_, rfl⟩
    intro s hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs
    have hN := hP c hc
    cases c with
    | N i => exact absurd trivial hN
    | E i j h => exact ⟨[.E i j h], [], [], rfl, by simp [IsEnt], by simp, by simp⟩
    | M i p α s t => exact ⟨[], [.M i p α s t], [], rfl, by simp, by simp [IsMeas], by simp⟩
    | X i s => exact ⟨[], [], [.X i s], rfl, by simp, by simp, by simp [IsCorr]⟩
    | Z i s => exact ⟨[], [], [.Z i s], rfl, by simp, by simp, by simp [IsCorr]⟩

/-- **BK09 Theorem 4.1**: standardization does not increase the depth. -/
theorem standardization : Standardization.{u} := by
  intro Q _ P P' hP hN hstar _
  refine le_csInf (cut_set_nonempty P hN) ?_
  rintro d ⟨parts, hne, hflat, hE, rfl⟩
  have hR : RelValid P.V ∅ parts.flatten := by
    rw [hflat]
    exact relValid_of_valid P hP
  obtain ⟨H, hI, hb⟩ := levels P.V parts ∅ hne hE hR
  have hI' : LevelInv ∅ H P'.cmds := levelInv_star hstar (by rw [← hflat]; exact hI)
  have hq : qdepth P' ≤ (parts.map fun s => qdepth (⟨P.V, ∅, ∅, s⟩ : Pattern Q)).sum :=
    qdepth_le_of_levels hI'.1 (by rw [V_of_star hstar]; exact hb)
  have hp : prepDepth P'.cmds ≤ (parts.map prepDepth).sum :=
    (prepDepth_le_of_perm (entPairs_perm_of_star hstar)).trans (by
      rw [← hflat]
      exact prepDepth_flatten parts)
  have hsum : (parts.map (partDepth P.V)).sum =
      (parts.map prepDepth).sum + (parts.map fun s => qdepth (⟨P.V, ∅, ∅, s⟩ : Pattern Q)).sum := by
    rw [← List.sum_map_add]
    rfl
  rw [hsum, stdDepth]
  omega

end QCertBench.BKDEPTH
