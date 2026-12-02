import QCertBench.GRAPHSTATE.Model

/-!
# LOCALCOMP: local complementation and the LC unitary (definitions)

Item `LOCALCOMP` (`items/LOCALCOMP/ITEM.md`), library block `localcomp` (a target of the GRAPHSTATE
family). This file only defines. `QCertBench.LOCALCOMP.Statement` states the item's claims about
these definitions. Later MBQC items (`pauliyz`, `paulix`) build on this file, so every definition
below is part of the frozen statement.

## Sources

* M. Hein, J. Eisert, H. J. Briegel, *Multi-party entanglement in graph states*,
  arXiv:quant-ph/0307130v7 (library source `HEB04`), §III.D, p. 10: "the edges set `E'` of
  `τ_a(G)` is obtained from the edge set `E` of `G` by `E' = E Δ E(N_a, N_a)`"; Proposition 8,
  Eq. (49) `U_a(G) = (−iσ_x^{(a)})^{1/2} ∏_{b∈N_a} (iσ_z^{(b)})^{1/2} ∝ √(K_G^{(a)})`.
* M. Hein, W. Dür, J. Eisert, R. Raussendorf, M. Van den Nest, H.-J. Briegel, *Entanglement in
  graph states and its applications*, arXiv:quant-ph/0602096v1 (library source `HDERVB06`),
  §2.2.2: Eq. (40) `√(±iσ_j) = e^{±i π/4 σ_j}`, p. 19; local complementation "complementing the
  subgraph of `G` induced by the neighborhood `N_a` of `a` and leaving the rest of the graph
  unchanged", p. 20; Eq. (43) `U^τ_a(G) = e^{−i π/4 σ_x^a} e^{i π/4 σ_z^{N_a}}`, p. 21.
* M. Van den Nest, J. Dehaene, B. De Moor, *Graphical description of the action of local Clifford
  transformations on graph states*, arXiv:quant-ph/0308151v2 (library source `VDD04`), §IV,
  Definition 1, p. 4 (the matrix form is stated in `Statement.lean`).

Formulas checked against rendered PDF pages on 2026-11-08 (HEB04 pp. 10, 15; HDERVB06 pp. 19,
21–22; VDD04 pp. 3–5).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Graphs** are Mathlib's `SimpleGraph V` (GRAPHSTATE's R2). The local complement
  `localComp G a` (`τ_a(G)`) has the adjacency: for two vertices `b, c` both in `N_a`, `b, c` are
  adjacent iff they are distinct and not adjacent in `G` (the complement of `G[N_a]`); for every
  other pair, the adjacency of `G`. That this is HEB04's `E Δ E(N_a, N_a)`, with `E(N_a, N_a)` all
  pairs of distinct vertices of `N_a` (the library's issue GS-5), and VDD04's matrix form, are
  claims.
* **`√(±iσ_j) = e^{±i π/4 σ_j}`** (HDERVB06 Eq. (40), the branch the library adopts, issue GS-2):
  `expPauli θ j = e^{iθσ_j}`, Mathlib's matrix exponential of `(iθ) σ_j` with PAULI's `pauliMat j`
  (`1 = X`, `2 = Y`, `3 = Z`).
* **`U^τ_a(G)`** (`lcOp G a`) is `e^{−i π/4 σ_x}` on `a` (VREG's `onSite`) times
  `∏_{b∈N_a} e^{i π/4 σ_z^b}`, the latter VREG's `onSet N_a` (the tensor product over `N_a`,
  HDERVB06 Eq. (9)), which VREG proved equal to the product of the one-site factors in any order.
  HDERVB06's `e^{i π/4 σ_z^{N_a}}` read with Eq. (9) literally would be the non-local
  `exp(i π/4 ∏_{b∈N_a} σ_z^b)`; the intended operator, HEB04's product, is taken (GS-2).
-/

namespace QCertBench.LOCALCOMP

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE

noncomputable section

universe u

variable {V : Type u}

/-! ## Local complementation `τ_a` -/

/-- **The local complement `τ_a(G)`** of `G` at `a` (HDERVB06 p. 20: "obtained by complementing the
subgraph of `G` induced by the neighborhood `N_a` of `a` and leaving the rest of the graph
unchanged"; HEB04 p. 10; VDD04 Definition 1): two vertices `b, c` of `N_a` are adjacent iff they are
distinct and not adjacent in `G`; any other pair is adjacent iff it is adjacent in `G`. -/
def localComp (G : SimpleGraph V) (a : V) : SimpleGraph V where
  Adj b c := (G.Adj a b ∧ G.Adj a c ∧ b ≠ c ∧ ¬ G.Adj b c) ∨
    (¬ (G.Adj a b ∧ G.Adj a c) ∧ G.Adj b c)
  symm := ⟨fun b c h => by
    rcases h with ⟨hb, hc, hne, hn⟩ | ⟨hnot, hbc⟩
    · exact Or.inl ⟨hc, hb, hne.symm, fun h' => hn h'.symm⟩
    · exact Or.inr ⟨fun h' => hnot ⟨h'.2, h'.1⟩, hbc.symm⟩⟩
  loopless := ⟨fun b h => by
    rcases h with ⟨_, _, hne, _⟩ | ⟨_, hbb⟩
    · exact hne rfl
    · exact G.irrefl hbb⟩

instance (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (a : V) :
    DecidableRel (localComp G a).Adj := fun b c =>
  inferInstanceAs (Decidable ((G.Adj a b ∧ G.Adj a c ∧ b ≠ c ∧ ¬ G.Adj b c) ∨
    (¬ (G.Adj a b ∧ G.Adj a c) ∧ G.Adj b c)))

/-! ## The `π/4` rotations and the LC unitary `U^τ_a(G)` -/

/-- **`e^{iθσ_j}`** for a real `θ` and PAULI's label `j` (`1 = X`, `2 = Y`, `3 = Z`): Mathlib's
exponential of the `2 × 2` matrix `(iθ) σ_j`. HDERVB06 Eq. (40): `√(±iσ_j) = e^{±i π/4 σ_j}` is
`expPauli (±π/4) j`. -/
def expPauli (θ : ℝ) (j : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((Complex.I * (θ : ℂ)) • pauliMat j)

variable [Fintype V] [DecidableEq V]

/-- **The LC unitary** `U^τ_a(G) = e^{−i π/4 σ_x^a} ∏_{b∈N_a} e^{i π/4 σ_z^b}` (HDERVB06 Eq. (43);
HEB04 Eq. (49), `(−iσ_x^{(a)})^{1/2} ∏_{b∈N_a} (iσ_z^{(b)})^{1/2}` with HDERVB06's branch (40)):
`e^{−i π/4 σ_x}` on the vertex `a`, times `e^{i π/4 σ_z}` on every neighbour of `a` (VREG's `onSet`,
the identity elsewhere). -/
def lcOp (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) : VOp V :=
  onSite a (expPauli (-(Real.pi / 4)) 1) * onSet (G.neighborFinset a) (expPauli (Real.pi / 4) 3)

end

end QCertBench.LOCALCOMP
