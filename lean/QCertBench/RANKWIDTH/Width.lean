import QCertBench.RANKWIDTH.CutRank
import QCertBench.ENTWIDTH.Width

/-!
# RANKWIDTH: rank-width

* `rankWidth_le`, `exists_eq_rankWidth`: the infimum over trees is a lower bound, and it is attained when there is a
  tree (`Nat.sInf_mem`); `rankWidthMin`, `rankWidthSmall`.
* `relabelTree`: a subcubic tree with its leaves relabelled along `e : V ≃ W` (ENTWIDTH's `BTree.map`); its edge cuts
  are the images of the old ones (`mem_cuts_relabelTree`). With `cutRankRelabel` this gives `rankWidthRelabel`.
* `rankWidthReal`: the cast to `ℝ` commutes with the maximum over cuts, and with the minimum over trees because the
  minimum is attained.
-/

namespace QCertBench.RANKWIDTH

open QCertBench.ENTWIDTH QCertBench.SCHMIDTGRAPH

noncomputable section

/-! ## The minimum over trees -/

section Min

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `max_{e∈T} rank_{𝔽₂} Γ(A^e_T, B^e_T)`. -/
abbrev treeRank (T : SubcubicTree V) : ℕ :=
  T.cuts.sup' T.cuts_nonempty fun A => cutRank G A

lemma rankWidth_le (T : SubcubicTree V) : rankWidth G ≤ treeRank G T :=
  ciInf_le (OrderBot.bddBelow _) T

lemma exists_eq_rankWidth [Nonempty (SubcubicTree V)] : ∃ T : SubcubicTree V, treeRank G T = rankWidth G :=
  Nat.sInf_mem (Set.range_nonempty fun T : SubcubicTree V => treeRank G T)

lemma rankWidth_of_isEmpty [IsEmpty (SubcubicTree V)] : rankWidth G = 0 :=
  Nat.iInf_of_empty _

end Min

/-- **The minimum in Eq. (8) is attained.** -/
theorem rankWidthMin : RankWidthMin := by
  intro V _ _ G _ h
  have := nonempty_subcubicTree h
  obtain ⟨T, hT⟩ := exists_eq_rankWidth G
  exact ⟨⟨T, hT⟩, by rintro _ ⟨T', rfl⟩; exact rankWidth_le G T'⟩

/-- **Fewer than two vertices.** -/
theorem rankWidthSmall : RankWidthSmall := by
  intro V _ _ G _ h
  have := isEmpty_subcubicTree (V := V) h
  exact ⟨inferInstance, rankWidth_of_isEmpty G⟩

/-! ## Relabelling -/

section Relabel

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- A subcubic tree with its leaves relabelled along `e : V ≃ W`. -/
def relabelTree (e : V ≃ W) (T : SubcubicTree V) : SubcubicTree W where
  left := T.left.map e
  right := T.right.map e
  nodup := by
    rw [BTree.leaves_map, BTree.leaves_map, ← List.map_append]
    exact List.Nodup.map e.injective T.nodup
  complete := fun w => by
    rw [BTree.leaves_map, BTree.leaves_map, ← List.map_append]
    exact List.mem_map.2 ⟨e.symm w, T.complete _, e.apply_symm_apply w⟩

lemma toFinset_map_equiv (e : V ≃ W) (l : List V) : (l.map e).toFinset = l.toFinset.map e.toEmbedding := by
  ext w
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_map_equiv]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨e.symm w, h, e.apply_symm_apply w⟩

/-- The edge cuts of the relabelled tree are the images of the old ones. -/
lemma mem_cuts_relabelTree (e : V ≃ W) (T : SubcubicTree V) {C : Finset W} :
    C ∈ (relabelTree e T).cuts ↔ ∃ A ∈ T.cuts, C = A.map e.toEmbedding := by
  rw [SubcubicTree.mem_cuts]
  simp only [relabelTree, BTree.leaves_map, BTree.lower_map, ← List.map_append, List.mem_map]
  constructor
  · rintro (rfl | ⟨_, ⟨s, hs, rfl⟩, rfl⟩)
    · exact ⟨_, SubcubicTree.mem_cuts.2 (Or.inl rfl), toFinset_map_equiv e _⟩
    · refine ⟨_, SubcubicTree.mem_cuts.2 (Or.inr ⟨s, hs, rfl⟩), ?_⟩
      rw [BTree.leaves_map, toFinset_map_equiv]
  · rintro ⟨A, hA, rfl⟩
    rcases SubcubicTree.mem_cuts.1 hA with rfl | ⟨s, hs, rfl⟩
    · exact Or.inl (toFinset_map_equiv e _).symm
    · refine Or.inr ⟨s.map e, ⟨s, hs, rfl⟩, ?_⟩
      rw [BTree.leaves_map, toFinset_map_equiv]

variable [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj]
  [DecidableRel G'.Adj]

lemma treeRank_relabelTree (φ : G ≃g G') (T : SubcubicTree V) :
    treeRank G' (relabelTree φ.toEquiv T) = treeRank G T := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun C hC => ?_
    obtain ⟨A, hA, rfl⟩ := (mem_cuts_relabelTree _ T).1 hC
    rw [cutRankRelabel V W G G' φ A]
    exact Finset.le_sup' (fun A => cutRank G A) hA
  · refine Finset.sup'_le _ _ fun A hA => ?_
    rw [← cutRankRelabel V W G G' φ A]
    exact Finset.le_sup' (fun C => cutRank G' C) ((mem_cuts_relabelTree _ T).2 ⟨A, hA, rfl⟩)

lemma rankWidth_le_of_iso (φ : G ≃g G') : rankWidth G' ≤ rankWidth G := by
  rcases isEmpty_or_nonempty (SubcubicTree V) with hV | hV
  · have hW : IsEmpty (SubcubicTree W) := by
      refine isEmpty_subcubicTree ?_
      rw [← φ.card_eq]
      by_contra h
      exact hV.false (nonempty_subcubicTree (by omega)).some
    rw [rankWidth_of_isEmpty G']
    exact Nat.zero_le _
  · obtain ⟨T, hT⟩ := exists_eq_rankWidth G
    calc rankWidth G' ≤ treeRank G' (relabelTree φ.toEquiv T) := rankWidth_le G' _
      _ = treeRank G T := treeRank_relabelTree φ T
      _ = rankWidth G := hT

end Relabel

/-- **Rank-width under a graph isomorphism.** -/
theorem rankWidthRelabel : RankWidthRelabel := fun _ _ _ _ _ _ _ _ _ _ φ =>
  le_antisymm (rankWidth_le_of_iso φ) (rankWidth_le_of_iso φ.symm)

/-! ## The real-valued form -/

lemma maxCut_cast {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : SubcubicTree V) : (T.maxCut fun A => (cutRank G A : ℝ)) = (treeRank G T : ℝ) := by
  apply le_antisymm
  · exact T.maxCut_le _ fun C hC => Nat.cast_le.2 (Finset.le_sup' (fun A => cutRank G A) hC)
  · obtain ⟨C, hC, hmax⟩ := Finset.exists_mem_eq_sup' T.cuts_nonempty fun A => cutRank G A
    rw [treeRank, hmax]
    exact T.le_maxCut (fun A => (cutRank G A : ℝ)) hC

/-- **Rank-width in the form of ENTWIDTH's widths.** -/
theorem rankWidthReal : RankWidthReal := by
  intro V _ _ G _
  simp_rw [maxCut_cast G]
  rcases isEmpty_or_nonempty (SubcubicTree V) with hV | hV
  · rw [rankWidth_of_isEmpty G, Real.iInf_of_isEmpty, Nat.cast_zero]
  · obtain ⟨T, hT⟩ := exists_eq_rankWidth G
    apply le_antisymm
    · exact le_ciInf fun T' => Nat.cast_le.2 (rankWidth_le G T')
    · rw [← hT]
      exact ciInf_le ⟨0, by rintro _ ⟨T', rfl⟩; exact Nat.cast_nonneg _⟩ T

end

end QCertBench.RANKWIDTH
