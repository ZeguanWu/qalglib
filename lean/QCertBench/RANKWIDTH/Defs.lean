import QCertBench.ENTWIDTH.Defs
import QCertBench.SCHMIDTGRAPH.Defs

/-!
# RANKWIDTH: cut-rank and rank-width of graphs (definitions)

Item `RANKWIDTH` (`items/RANKWIDTH/ITEM.md`), library block `rankwidth` (family MBRES). This file only defines;
`QCertBench.RANKWIDTH.Statement` states the item's claims. Every definition below is part of the frozen statement.

## Source

M. Van den Nest, W. Dür, G. Vidal, H. J. Briegel, *Classical simulation versus universality in measurement based
quantum computation*, arXiv:quant-ph/0608060v1 (`VDVB07`), §II A, Eqs. (6) and (8), p. 3, after Oum's thesis (its
Ref. [13]); the subcubic trees are those of the χ-width, Eq. (2), p. 2. Checked on rendered pages (2026-11-14).
VMDB06 (arXiv:quant-ph/0604010v2, p. 2) names rank width and the cut-rank, citing Oum, without defining them.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Graphs.** A graph `G = (V, E)` is Mathlib's `SimpleGraph V` on a finite vertex type `V` (VDVB07:
  `V := {1, …, n}`), as in items GRAPHSTATE and SCHMIDTGRAPH.
* **The cut matrix** `Γ(A, B) := (Γ_ab)_{a∈A, b∈B}` (Eq. (6)) is item SCHMIDTGRAPH's `cutMat G A`, reused by name:
  the `|A| × |B|` submatrix of Mathlib's adjacency matrix over `𝔽₂ = ZMod 2` (`Γ_ab = 1` if `{a, b} ∈ E`, else `0`),
  rows `A`, columns `B = V ∖ A`. A bipartition `(A, B)` is given by `A : Finset V`; `B` is its complement.
* **The cut-rank** (`cutRank`) is `rank_{𝔽₂} Γ(A, B)`, Mathlib's `Matrix.rank` over `ZMod 2`.
* **Subcubic trees and their edge bipartitions** are item ENTWIDTH's, reused by name: `SubcubicTree V` (two rooted
  full binary trees joined at the edge `e₀`, whose leaves are the vertices, each once) and `SubcubicTree.cuts` (one
  side `A^e_T` of the bipartition `(A^e_T, B^e_T)` for each edge `e`, leaf edges included). Eq. (8) minimizes "again
  over subcubic trees as in the definition of χ-width", which is ENTWIDTH's Eq. (13).
* **Rank-width** (`rankWidth`, Eq. (8)) is `min_T max_{e∈T} rank_{𝔽₂} Γ(A^e_T, B^e_T)`: the maximum over the finite
  nonempty set of edge cuts (`Finset.sup'`), and the minimum over trees as an infimum in `ℕ`, which is attained when
  there is a tree. With fewer than two vertices there is no tree, and the infimum over the empty family is `0`, as in
  ENTWIDTH (issue MBR-2: the source leaves this case undefined).
-/

namespace QCertBench.RANKWIDTH

open Matrix QCertBench.ENTWIDTH QCertBench.SCHMIDTGRAPH

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The cut-rank** `rank_{𝔽₂} Γ(A, B)` (VDVB07 Eq. (6), p. 3; Oum's cut-rank): the rank over `𝔽₂` of the cut matrix
`Γ(A, B) = (Γ_ab)_{a∈A, b∈B}`, item SCHMIDTGRAPH's `cutMat G A`, for the bipartition `(A, V ∖ A)`. -/
def cutRank (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : ℕ :=
  (cutMat G A).rank

/-- **The rank-width** (VDVB07 Eq. (8), p. 3, after Oum): `rwd(G) = min_T max_{e∈T} rank_{𝔽₂} Γ(A^e_T, B^e_T)`, the
minimum over the subcubic trees `T` whose leaves are the vertices of `G` (item ENTWIDTH's `SubcubicTree V`), of the
maximum over the edge cuts of `T` (item ENTWIDTH's `SubcubicTree.cuts`). -/
def rankWidth (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ⨅ T : SubcubicTree V, T.cuts.sup' T.cuts_nonempty fun A => cutRank G A

end

end QCertBench.RANKWIDTH
