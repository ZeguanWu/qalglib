import QCertBench.RANKWIDTH.Main
import QCertBench.ENTWIDTH.Sanity

/-!
# RANKWIDTH: sanity checks

* **The values are not trivial**: the edgeless graph has rank-width `0` on every vertex set (`rankWidth_bot`), while the
  graph with one edge on two vertices, `K₂`, has cut-rank `1` across its only edge and rank-width `1`
  (`rankWidth_top_two`). A graph on one vertex has rank-width `0` (`rankWidth_one`, the convention of issue MBR-2).
* **The hypotheses of every claim hold together**: a graph isomorphism (`CutRankRelabel`, `RankWidthRelabel`), at least
  two vertices (`RankWidthMin`) and fewer than two (`RankWidthSmall`) all occur (`hyps`).

VDVB07's own examples, `rwd(L₆) = 1` (p. 4) and `rwd(C₆) = 2` (§IV C), are not checked here: issue RANKWIDTH-1.
-/

namespace QCertBench.RANKWIDTH

open Matrix QCertBench.ENTWIDTH QCertBench.SCHMIDTGRAPH

noncomputable section

/-! ## The edgeless graph -/

lemma cutRank_bot {V : Type} [Fintype V] [DecidableEq V] (A : Finset V) :
    cutRank (⊥ : SimpleGraph V) A = 0 := by
  have h : cutMat (⊥ : SimpleGraph V) A = 0 := by
    ext a b
    simp [cutMat]
  rw [cutRank, h, rank_zero]

/-- **The edgeless graph has rank-width `0`.** -/
theorem rankWidth_bot {V : Type} [Fintype V] [DecidableEq V] : rankWidth (⊥ : SimpleGraph V) = 0 := by
  rcases isEmpty_or_nonempty (SubcubicTree V) with hV | hV
  · exact rankWidth_of_isEmpty _
  · obtain ⟨T, hT⟩ := exists_eq_rankWidth (⊥ : SimpleGraph V)
    rw [← hT]
    exact Nat.le_zero.1 (Finset.sup'_le _ _ fun A _ => (cutRank_bot A).le)

/-! ## The one-edge graph `K₂` -/

/-- In `K₂`, the cut `({a}, {b})` is the `1 × 1` matrix `(1)`, of rank `1`. -/
lemma cutRank_top_two (a : Fin 2) : cutRank (⊤ : SimpleGraph (Fin 2)) {a} = 1 := by
  have h1 : Fintype.card {x // x ∈ ({a} : Finset (Fin 2))} = 1 := by simp
  have h2 : Fintype.card {y // y ∉ ({a} : Finset (Fin 2))} = 1 := by revert a; decide
  set e₁ := (Fintype.equivFinOfCardEq h1).symm
  set e₂ := (Fintype.equivFinOfCardEq h2).symm
  have hne : ((e₁ 0 : {x // x ∈ ({a} : Finset (Fin 2))}) : Fin 2) ≠
      (e₂ 0 : {y // y ∉ ({a} : Finset (Fin 2))}) := by
    intro h
    have hx := (e₁ 0).2
    rw [h] at hx
    exact (e₂ 0).2 hx
  have h : (cutMat (⊤ : SimpleGraph (Fin 2)) {a}).submatrix e₁ e₂ = 1 := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [cutMat, hne]
  rw [cutRank, ← rank_submatrix _ e₁ e₂, h, rank_one, Fintype.card_fin]

/-- **`K₂` has rank-width `1`.** -/
theorem rankWidth_top_two : rankWidth (⊤ : SimpleGraph (Fin 2)) = 1 := by
  apply le_antisymm
  · let T : SubcubicTree (Fin 2) := twoLeaves 0 1 (by decide) (by decide)
    refine (rankWidth_le _ T).trans (Finset.sup'_le _ _ fun C hC => ?_)
    have hC' : C = {0} := by
      simpa [T, twoLeaves, SubcubicTree.cuts, BTree.lower, BTree.leaves] using hC
    rw [hC', cutRank_top_two]
  · have := nonempty_subcubicTree (V := Fin 2) (by simp)
    obtain ⟨T, hT⟩ := exists_eq_rankWidth (⊤ : SimpleGraph (Fin 2))
    rw [← hT]
    have hmem : T.left.leaves.toFinset ∈ T.cuts := SubcubicTree.mem_cuts.2 (Or.inl rfl)
    refine le_trans ?_ (Finset.le_sup' (fun A => cutRank (⊤ : SimpleGraph (Fin 2)) A) hmem)
    rcases left_cut_two T with h | h <;> rw [h, cutRank_top_two]

/-! ## One vertex -/

/-- **A graph on one vertex has rank-width `0`** (no subcubic tree; issue MBR-2). -/
theorem rankWidth_one (G : SimpleGraph (Fin 1)) [DecidableRel G.Adj] : rankWidth G = 0 :=
  (rankWidthSmall (Fin 1) G (by simp)).2

/-! ## The hypotheses -/

/-- **The hypotheses hold together**: a graph isomorphism exists, and vertex sets with at least two and with fewer than
two elements exist. -/
theorem hyps : Nonempty ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) ∧ 2 ≤ Fintype.card (Fin 2) ∧
    Fintype.card (Fin 1) < 2 :=
  ⟨⟨SimpleGraph.Iso.refl⟩, by simp, by simp⟩

end

end QCertBench.RANKWIDTH
