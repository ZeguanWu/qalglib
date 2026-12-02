import QCertBench.GRAPHSTATE.Model

/-!
# GRAPHBASIS: the graph-state basis (definitions)

Item `GRAPHBASIS` (`items/GRAPHBASIS/ITEM.md`), library block `graphbasis` (HDERVB06
Proposition 3). This file only defines; it proves nothing. `QCertBench.GRAPHBASIS.Statement`
states the item's claims. Later MBQC items (`cluster`, `schmidtgraph`, `stabtograph`,
`graphcert`) use these definitions, so they are part of the frozen statement.

## Source

* M. Hein, W. Dür, J. Eisert, R. Raussendorf, M. Van den Nest, H.-J. Briegel, *Entanglement in
  graph states and its applications*, arXiv:quant-ph/0602096v1 (library source `HDERVB06`), §2.2,
  Proposition 3 ("Graph state basis") with proof, Eqs. (28)–(32), p. 16.

Formulas checked against a rendered PDF page on 2026-11-08 (HDERVB06 p. 16).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Graphs, registers and operators** are GRAPHSTATE's and VREG's: a simple graph
  `G : SimpleGraph V` with `[DecidableRel G.Adj]` on a vertex type with `[Fintype V]
  [DecidableEq V]`; `|G⟩ = graphState G`; `K_a = corrOp G a`; `σ_z^W = onSet W pauliZMat` (VREG's
  HDERVB06 Eq. (9), the identity off `W`).
* **The labels `W ⊆ V`** are `Finset V`. HDERVB06 identifies a subset `W` with its binary vector
  `(W_1, …, W_N)`, `W_a = 1` iff `a ∈ W` (§1.2; "where `W = (W_1, …, W_N)`", p. 16).
* **`|W⟩_G = σ_z^W |G⟩`** (`graphBasis`, Eq. (28)).
* **`(-1)^{W_a}`** (`wSign`, Eq. (29)): `W_a` is `1` if `a ∈ W` and `0` otherwise (the
  `δ_{a∈W}` of Eq. (31)).
-/

namespace QCertBench.GRAPHBASIS

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **The graph-state basis vector** `|W⟩_G = σ_z^W |G⟩` for `W ⊆ V` (HDERVB06 Proposition 3,
Eq. (28), p. 16): VREG's `σ_z^W` (`onSet W pauliZMat`, `σ_z` on the vertices of `W` and the
identity elsewhere) applied to GRAPHSTATE's graph state `|G⟩`. -/
def graphBasis (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) : VState V :=
  vact (onSet W pauliZMat) (graphState G)

omit [Fintype V] in
/-- **The eigenvalue** `(-1)^{W_a}` of `K_a` on `|W⟩_G` (HDERVB06 Eq. (29)), with `W_a = 1` if
`a ∈ W` and `W_a = 0` otherwise (Eq. (31): `δ_{a∈W}`). -/
def wSign (W : Finset V) (a : V) : ℂ :=
  (-1) ^ (if a ∈ W then 1 else 0)

end

end QCertBench.GRAPHBASIS
