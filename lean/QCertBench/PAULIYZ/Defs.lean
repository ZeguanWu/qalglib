import QCertBench.LOCALCOMP.Model

/-!
# PAULIYZ (with PAULIX): Pauli measurements on graph states (definitions)

Combined item `PAULIYZ` (`items/PAULIYZ/ITEM.md`): library blocks `pauliyz` (item 197) and `paulix`
(item 198) of the GRAPHSTATE family. This file only defines; `QCertBench.PAULIYZ.Statement` states
the claims. Every definition below is part of the frozen statement.

## Sources

* M. Hein, J. Eisert, H. J. Briegel, *Multiparty entanglement in graph states*,
  arXiv:quant-ph/0307130v7 (library source `HEB04`): §III.A, Eqs. (29)–(37) and Proposition 1,
  pp. 5–6; Eqs. (51)–(53), p. 11; the proof of Proposition 1, §IV, Eqs. (54)–(74), pp. 11–13.
  HEB04 works up to scalar factors by convention (p. 5: "we will write `|ψ⟩ = |ψ'⟩` … if `|ψ⟩` and
  `|ψ'⟩` are identical up to a scalar complex factor, disregarding normalization").
* M. Hein, W. Dür, J. Eisert, R. Raussendorf, M. Van den Nest, H.-J. Briegel, *Entanglement in
  graph states and its applications*, arXiv:quant-ph/0602096v1 (library source `HDERVB06`): p. 9,
  Eq. (7) (`P^a_{z,±} = (1 ± σ_z^a)/2`, "the projector onto the eigenvector `|z,±⟩` of `σ_z^a` with
  eigenvalue `±1` (similarly for `σ_x^a` and `σ_y^a`)") and the deletion `G ∖ a`; §3,
  Proposition 7, Eqs. (96)–(101), p. 35, and its proof, Eqs. (102)–(105), p. 36.

## Model

The register, operators and splits are item VREG's; graph states and correlation operators are
item GRAPHSTATE's; local complementation `localComp`, the rotations `expPauli θ j = e^{iθσ_j}` and
the LC unitary `lcOp` are item LOCALCOMP's (all accepted). `√(±iσ_j)` is `expPauli (±π/4) j`
(HDERVB06 Eq. (40); issue GS-2).

* The outcome `±1` is `s : Fin 2` (`0 ↦ +1`, `1 ↦ −1`), with `sgn s = ±1`.
* `pauliProj j s = (1 ± σ_j)/2` (PAULI's label `j`: `1 = x`, `2 = y`, `3 = z`) is HDERVB06
  Eq. (7); on the register it is VREG's `onSite a` (`P^a_{j,±}`).
* `zKet`, `xKet`, `yKet` are the eigenvectors `|j,±⟩` of `σ_j` (one-qubit states, CIRCUIT's
  `State 1`): `|0⟩`, `|1⟩`; `(|0⟩ ± |1⟩)/√2`; `(|0⟩ ± i|1⟩)/√2`.
* `deleteVertex G a` is `G ∖ a` (HDERVB06 p. 9; HEB04's `G − {a}`): `G` restricted to the
  remaining vertices `{b // b ≠ a}`, VREG's register for the Pauli rules (`vertexSplit a`).
* `nbhdDel G a c` is `N_c ∖ {a}` as a set of remaining vertices.
* `pauliMeas a j` is the measurement of `σ_j` at `a` (outcome `s` has the projection
  `P^a_{j,±}`), and `withVertex a φ χ` is `|φ⟩^a ⊗ χ` along VREG's `vertexSplit a`.
* `uZ`, `uY`, `uX` are the local unitaries `U^a_{z,±}`, `U^a_{y,±}`, `U^a_{x,±}` of HEB04
  Eqs. (31)–(34) and HDERVB06 Eqs. (99)–(101), on the remaining vertices.
* `xGraph G h` is the graph `τ_{b_0}(τ_a ∘ τ_{b_0}(G) − a)` of HDERVB06 Eq. (98) and HEB04
  Eq. (53), and `heb37Graph G a b0` is HEB04's Eq. (37) graph
  `G Δ E(N_{b_0}, N_a) Δ E(N_{b_0} ∩ N_a, N_{b_0} ∩ N_a) Δ E({b_0}, N_a − {b_0}) − {a}`, with
  `E(A, B)` read as all pairs `{u, v}` of distinct vertices with one end in `A` and the other in
  `B` (the reading the rules need; HEB04 uses `E(A, B)` for existing edges in its Eq. (4)).
-/

namespace QCertBench.PAULIYZ

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.LOCALCOMP

noncomputable section

universe u

/-! ## Outcomes, projectors and eigenvectors -/

/-- The value `±1` of the outcome `s`: `+1` for `s = 0`, `−1` for `s = 1`. -/
def sgn (s : Fin 2) : ℂ :=
  if s = 0 then 1 else -1

/-- **`P_{j,±} = (1 ± σ_j)/2`** (HDERVB06 Eq. (7), p. 9: the projector onto the eigenvector
`|j,±⟩` of `σ_j` with eigenvalue `±1`), for PAULI's label `j` (`1 = x`, `2 = y`, `3 = z`). On the
register, `onSite a (pauliProj j s)` is `P^a_{j,±}`. -/
def pauliProj (j : Fin 4) (s : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + sgn s • pauliMat j)

/-- `|z,±⟩`: `|z,+⟩ = |0⟩`, `|z,−⟩ = |1⟩` (HDERVB06 p. 9: "`|0⟩` and `|1⟩` are the eigenvectors of
the Pauli matrix `σ_z` with eigenvalue `+1` and `−1`"). -/
def zKet (s : Fin 2) : State 1 :=
  ket fun _ => s

/-- `|x,±⟩ = (|0⟩ ± |1⟩)/√2`, the eigenvector of `σ_x` with eigenvalue `±1` (`|x,+⟩` is
GRAPHSTATE's `|+⟩`). -/
def xKet (s : Fin 2) : State 1 :=
  WithLp.toLp 2 fun x => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if x 0 = 0 then 1 else sgn s)

/-- `|y,±⟩ = (|0⟩ ± i|1⟩)/√2`, the eigenvector of `σ_y` with eigenvalue `±1`. -/
def yKet (s : Fin 2) : State 1 :=
  WithLp.toLp 2 fun x => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if x 0 = 0 then 1 else Complex.I * sgn s)

/-! ## Deleting the measured vertex -/

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **`G ∖ a`** (HDERVB06 p. 9: "When a vertex `a` is deleted in a graph `G`, together with all edges
incident with `a`, one obtains a new graph, denoted by `G ∖ a`"; HEB04's `G − {a}`): `G` on the
remaining vertices `{b // b ≠ a}` (Mathlib's `SimpleGraph.comap` along the inclusion). -/
def deleteVertex (G : SimpleGraph V) (a : V) : SimpleGraph {b // b ≠ a} :=
  G.comap Subtype.val

instance (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    DecidableRel (deleteVertex G a).Adj := fun b c =>
  inferInstanceAs (Decidable (G.Adj b.1 c.1))

/-- `N_c ∖ {a}`: the neighbours of `c` in `G` other than `a`, as remaining vertices. -/
def nbhdDel (G : SimpleGraph V) [DecidableRel G.Adj] (a c : V) : Finset {b // b ≠ a} :=
  Finset.univ.filter fun b => G.Adj c b.1

/-! ## The measurement and the state after it -/

/-- **The measurement of `σ_j` at the vertex `a`**: outcome `s` has the projection `P^a_{j,±}`
(VREG's `onSite a`), acting on the register (HDERVB06 p. 35: "a projective measurement of some
Pauli operator `σ_x`, `σ_y` or `σ_z` at a single vertex `a`"). -/
def pauliMeas (a : V) (j : Fin 4) (s : Fin 2) : VState V →L[ℂ] VState V :=
  vact (onSite a (pauliProj j s))

/-- **`|φ⟩^a ⊗ χ`**: the one-qubit state `φ` on the vertex `a` and the state `χ` on the remaining
vertices (VREG's `vertexSplit a`; the form of HEB04 Eq. (35) and HDERVB06 Eqs. (96)–(98)). -/
def withVertex (a : V) (φ : State 1) (χ : VState {b // b ≠ a}) : VState V :=
  relabel (vertexSplit a) (vtensor χ φ)

/-! ## The local unitaries `U^a_{i,±}` (HEB04 Eqs. (31)–(34); HDERVB06 Eqs. (99)–(101)) -/

/-- **`U^a_{z,+} = 1`, `U^a_{z,−} = ∏_{b∈N_a} σ_z^b`** (HEB04 Eq. (31); HDERVB06 Eq. (99),
`σ_z^{N_a}`), on the remaining vertices (VREG's `onSet`). -/
def uZ (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (s : Fin 2) : VOp {b // b ≠ a} :=
  if s = 0 then 1 else onSet (nbhdDel G a a) (pauliMat 3)

/-- **`U^a_{y,+} = ∏_{b∈N_a} (−iσ_z^b)^{1/2}`, `U^a_{y,−} = ∏_{b∈N_a} (iσ_z^b)^{1/2}`** (HEB04
Eq. (32); HDERVB06 Eq. (100), `√(∓iσ_z)^{N_a}`), with `√(∓iσ_z) = e^{∓i π/4 σ_z}` (HDERVB06
Eq. (40)). -/
def uY (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (s : Fin 2) : VOp {b // b ≠ a} :=
  onSet (nbhdDel G a a) (expPauli (if s = 0 then -(Real.pi / 4) else Real.pi / 4) 3)

/-- The special neighbour `b_0 ∈ N_a` as a remaining vertex (`b_0 ≠ a` since they are adjacent). -/
def keptVertex (G : SimpleGraph V) {a b0 : V} (h : G.Adj a b0) : {b // b ≠ a} :=
  ⟨b0, (G.ne_of_adj h).symm⟩

/-- **`U^a_{x,+} = (+iσ_y^{b_0})^{1/2} ∏_{b∈N_a−N_{b_0}−{b_0}} σ_z^b`,
`U^a_{x,−} = (−iσ_y^{b_0})^{1/2} ∏_{b∈N_{b_0}−N_a−{a}} σ_z^b`** (HEB04 Eqs. (33)–(34); HDERVB06
Eq. (101), `√(±iσ_y^{b_0}) σ_z^{N_a∖(N_{b_0}∪b_0)}`, `√(−iσ_y^{b_0}) σ_z^{N_{b_0}∖(N_a∪a)}`), with
`√(±iσ_y) = e^{±i π/4 σ_y}` (HDERVB06 Eq. (40)); the two factors act on different vertices. -/
def uX (G : SimpleGraph V) [DecidableRel G.Adj] {a b0 : V} (h : G.Adj a b0) (s : Fin 2) :
    VOp {b // b ≠ a} :=
  onSite (keptVertex G h) (expPauli (if s = 0 then Real.pi / 4 else -(Real.pi / 4)) 2) *
    onSet (if s = 0 then Finset.univ.filter fun b : {b // b ≠ a} =>
        G.Adj a b.1 ∧ ¬ G.Adj b0 b.1 ∧ b.1 ≠ b0
      else Finset.univ.filter fun b : {b // b ≠ a} => G.Adj b0 b.1 ∧ ¬ G.Adj a b.1)
      (pauliMat 3)

/-! ## The graph after a `σ_x` measurement -/

/-- **`τ_{b_0}(τ_a ∘ τ_{b_0}(G) − a)`** (HDERVB06 Eq. (98); HEB04 Eq. (53)): local complementation at
`b_0`, then at `a`, deletion of `a`, and local complementation at `b_0` on the remaining vertices. -/
def xGraph (G : SimpleGraph V) [DecidableRel G.Adj] {a b0 : V} (h : G.Adj a b0) :
    SimpleGraph {b // b ≠ a} :=
  localComp (deleteVertex (localComp (localComp G b0) a) a) (keptVertex G h)

instance (G : SimpleGraph V) [DecidableRel G.Adj] {a b0 : V} (h : G.Adj a b0) :
    DecidableRel (xGraph G h).Adj := fun u v =>
  inferInstanceAs
    (Decidable ((localComp (deleteVertex (localComp (localComp G b0) a) a) (keptVertex G h)).Adj u v))

/-- The adjacency of HEB04's Eq. (37) graph before deleting `a`:
`G Δ E(N_{b_0}, N_a) Δ E(N_{b_0} ∩ N_a, N_{b_0} ∩ N_a) Δ E({b_0}, N_a − {b_0})` (`Δ` of edge
sets is `Xor` of memberships), with `E(A, B)` the pairs `{u, v}` of distinct vertices with
`u ∈ A, v ∈ B` or `u ∈ B, v ∈ A`. -/
def heb37Adj (G : SimpleGraph V) (a b0 u v : V) : Prop :=
  Xor (Xor (Xor (G.Adj u v)
      (u ≠ v ∧ ((G.Adj b0 u ∧ G.Adj a v) ∨ (G.Adj a u ∧ G.Adj b0 v))))
      (u ≠ v ∧ (G.Adj b0 u ∧ G.Adj a u) ∧ (G.Adj b0 v ∧ G.Adj a v)))
    (u ≠ v ∧ ((u = b0 ∧ G.Adj a v ∧ v ≠ b0) ∨ (G.Adj a u ∧ u ≠ b0 ∧ v = b0)))

omit [Fintype V] [DecidableEq V] in
theorem heb37Adj_symm (G : SimpleGraph V) (a b0 u v : V) :
    heb37Adj G a b0 u v → heb37Adj G a b0 v u := by
  intro h
  have e0 : (v ≠ u) ↔ (u ≠ v) := ne_comm
  have e1 : G.Adj v u ↔ G.Adj u v := G.adj_comm v u
  have h1 : ((G.Adj b0 v ∧ G.Adj a u) ∨ (G.Adj a v ∧ G.Adj b0 u)) ↔
      ((G.Adj b0 u ∧ G.Adj a v) ∨ (G.Adj a u ∧ G.Adj b0 v)) :=
    ⟨fun h => h.elim (fun ⟨x, y⟩ => Or.inr ⟨y, x⟩) (fun ⟨x, y⟩ => Or.inl ⟨y, x⟩),
      fun h => h.elim (fun ⟨x, y⟩ => Or.inr ⟨y, x⟩) (fun ⟨x, y⟩ => Or.inl ⟨y, x⟩)⟩
  have h2 : ((G.Adj b0 v ∧ G.Adj a v) ∧ (G.Adj b0 u ∧ G.Adj a u)) ↔
      ((G.Adj b0 u ∧ G.Adj a u) ∧ (G.Adj b0 v ∧ G.Adj a v)) := and_comm
  have h3 : ((v = b0 ∧ G.Adj a u ∧ u ≠ b0) ∨ (G.Adj a v ∧ v ≠ b0 ∧ u = b0)) ↔
      ((u = b0 ∧ G.Adj a v ∧ v ≠ b0) ∨ (G.Adj a u ∧ u ≠ b0 ∧ v = b0)) :=
    ⟨fun h => h.elim (fun ⟨x, y, z⟩ => Or.inr ⟨y, z, x⟩) (fun ⟨x, y, z⟩ => Or.inl ⟨z, x, y⟩),
      fun h => h.elim (fun ⟨x, y, z⟩ => Or.inr ⟨y, z, x⟩) (fun ⟨x, y, z⟩ => Or.inl ⟨z, x, y⟩)⟩
  unfold heb37Adj at h ⊢
  rw [e0, e1, h1, h2, h3]
  exact h

/-- **HEB04's Eq. (37) graph** `G′ = G Δ E(N_{b_0}, N_a) Δ E(N_{b_0} ∩ N_a, N_{b_0} ∩ N_a)
Δ E({b_0}, N_a − {b_0}) − {a}` (HEB04 Proposition 1, p. 5), on the remaining vertices. -/
def heb37Graph (G : SimpleGraph V) (a b0 : V) : SimpleGraph {b // b ≠ a} where
  Adj u v := heb37Adj G a b0 u.1 v.1
  symm := ⟨fun u v h => heb37Adj_symm G a b0 u.1 v.1 h⟩
  loopless := ⟨fun u h => by
    simp only [heb37Adj, ne_eq, not_true_eq_false, false_and, G.irrefl] at h
    simp [Xor] at h⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (a b0 u v : V) :
    Decidable (heb37Adj G a b0 u v) := by
  unfold heb37Adj Xor
  exact instDecidableOr

instance (G : SimpleGraph V) [DecidableRel G.Adj] (a b0 : V) :
    DecidableRel (heb37Graph G a b0).Adj := fun u v =>
  inferInstanceAs (Decidable (heb37Adj G a b0 u.1 v.1))

end

end QCertBench.PAULIYZ
