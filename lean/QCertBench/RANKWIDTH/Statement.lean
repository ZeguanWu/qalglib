import QCertBench.RANKWIDTH.Defs

/-!
# RANKWIDTH: the statement (VDVB07 Eqs. (6) and (8), with facts about the definitions)

Item `RANKWIDTH` (`items/RANKWIDTH/ITEM.md`), library block `rankwidth`. The definitions are in
`QCertBench.RANKWIDTH.Defs`; the cut matrix is item SCHMIDTGRAPH's `cutMat`, and the subcubic trees and their edge cuts
are item ENTWIDTH's.

The block is a definition: VDVB07 (arXiv:quant-ph/0608060v1) defines the cut matrix (Eq. (6)) and rank-width (Eq. (8))
on p. 3 and proves nothing about them there. The claims below are the definitions made explicit and local derivations
that later items use; none is a source theorem.

* `CutMatrix` (Eq. (6)): the entries of `Γ(A, B)` are `Γ_ab`, `1` on an edge and `0` otherwise.
* `CutRankSymm`: `rank_{𝔽₂} Γ(B, A) = rank_{𝔽₂} Γ(A, B)`, so it does not matter which side of `(A^e_T, B^e_T)` an edge
  cut records.
* `CutRankRelabel`, `RankWidthRelabel`: invariance under relabelling the vertices (graph isomorphisms).
* `RankWidthMin`: the minimum over trees in Eq. (8) is attained when there is a tree (at least two vertices).
* `RankWidthSmall`: with fewer than two vertices there is no subcubic tree, and `rwd(G) = 0` (the convention of
  `Defs`, issue MBR-2).
* `RankWidthReal`: `rwd(G)` as a real number has the form of item ENTWIDTH's widths, `⨅_T T.maxCut f`.

Not claimed (`ITEM.md`): `rwd(L₆) = χ_wd(|L₆⟩) = 1` for the six-vertex path (VDVB07 p. 4, asserted without proof; rule 5);
Eq. (7) and `χ_wd = E_wd = rwd` (item EWRANKWIDTH); every result VDVB07 and VMDB06 cite for rank-width (issue MBR-3):
bounded rank-width of cographs, trees, distance-hereditary graphs and graphs of bounded tree- or clique-width,
`rwd ≥ log₂(cwd + 1) − 1`, and the rank-width of grids.
-/

namespace QCertBench.RANKWIDTH

open QCertBench.ENTWIDTH QCertBench.SCHMIDTGRAPH

/-- **VDVB07 Eq. (6)** (p. 3): `Γ(A, B) = (Γ_ab)_{a∈A, b∈B}`, where `Γ_ab = 1` if `{a, b} ∈ E` and `Γ_ab = 0`
otherwise: the entries of item SCHMIDTGRAPH's `cutMat G A` for every `a ∈ A` and `b ∈ B = V ∖ A`. -/
def CutMatrix : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (a : {a // a ∈ A}) (b : {b // b ∉ A}), cutMat G A a b = if G.Adj a.1 b.1 then 1 else 0

/-- **The cut-rank does not depend on the side** (a local derivation): `rank_{𝔽₂} Γ(B, A) = rank_{𝔽₂} Γ(A, B)` for every
bipartition `(A, B)`, `B = V ∖ A`. -/
def CutRankSymm : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V),
    cutRank G Aᶜ = cutRank G A

/-- **The cut-rank under relabelling the vertices** (a local derivation): an isomorphism `φ : G ≃g G'` carries the
cut-rank of `(A, V ∖ A)` in `G` to that of `(φ(A), W ∖ φ(A))` in `G'`. -/
def CutRankRelabel : Prop :=
  ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (G : SimpleGraph V) (G' : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (φ : G ≃g G') (A : Finset V),
    cutRank G' (A.map φ.toEquiv.toEmbedding) = cutRank G A

/-- **Rank-width under relabelling the vertices** (a local derivation; VDVB07 numbers the vertices
`V = {1, …, n}`): isomorphic graphs have the same rank-width. -/
def RankWidthRelabel : Prop :=
  ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (G : SimpleGraph V) (G' : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel G'.Adj], (G ≃g G') → rankWidth G' = rankWidth G

/-- **The minimum in VDVB07 Eq. (8) is attained** (a local derivation): for a graph with at least two vertices,
`rwd(G)` is the least value of `max_{e∈T} rank_{𝔽₂} Γ(A^e_T, B^e_T)` over the subcubic trees `T`. -/
def RankWidthMin : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 2 ≤ Fintype.card V →
    IsLeast (Set.range fun T : SubcubicTree V => T.cuts.sup' T.cuts_nonempty fun A => cutRank G A) (rankWidth G)

/-- **Fewer than two vertices** (issue MBR-2; the convention of `Defs`): there is no subcubic tree, and
`rwd(G) = 0`. -/
def RankWidthSmall : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V < 2 →
    IsEmpty (SubcubicTree V) ∧ rankWidth G = 0

/-- **Rank-width in the form of item ENTWIDTH's widths** (a local derivation): `rwd(G)`, as a real number, is
`⨅_T max_{e∈T} rank_{𝔽₂} Γ(A^e_T, B^e_T)` with ENTWIDTH's `maxCut`, the form of `entWidth` and `chiWidth`. -/
def RankWidthReal : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (rankWidth G : ℝ) = ⨅ T : SubcubicTree V, T.maxCut fun A => (cutRank G A : ℝ)

/-- **The statement of item `RANKWIDTH`.** -/
def Statement : Prop :=
  CutMatrix ∧ CutRankSymm ∧ CutRankRelabel ∧ RankWidthRelabel ∧ RankWidthMin ∧ RankWidthSmall ∧ RankWidthReal

end QCertBench.RANKWIDTH
