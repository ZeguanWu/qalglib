import QCertBench.GRAPHBASIS.Model

/-!
# CLUSTER: cluster states (definitions)

Item `CLUSTER` (`items/CLUSTER/ITEM.md`), library block `cluster` (used by `gadgetthm`,
`clustergates`, `cluster2duniv` and `ewunbounded`). This file only defines; its only proof is that
the `S^{ab}` of Eq. (5) commute, which the product over the lattice pairs needs.
`QCertBench.CLUSTER.Statement` states the item's claims. Later MBQC items build on these
definitions, so they are part of the frozen statement.

## Sources

* R. Raussendorf, D. E. Browne, H. J. Briegel, *Measurement-based quantum computation with cluster
  states*, arXiv:quant-ph/0301052v2 (library source `RBB03`), §I A, pp. 2–4: Eqs. (1)–(2) (the
  eigenvalue equations and the correlation operators `K^{(a)}`), Eqs. (5)–(6) (`S^{(C)}`, `γ_d` and
  `S^{ab}`), Eqs. (7)–(14), Eq. (22) (the edges of the cluster's graph).
* R. Raussendorf, H. J. Briegel, *Quantum computing via measurements only*,
  arXiv:quant-ph/0010033v1 (library source `RB01`), Eq. (1), p. 1.
* M. Hein et al., arXiv:quant-ph/0602096v1 (`HDERVB06`), §4.2, p. 37: "a `d`-dimensional cluster
  state is represented by a graph of the form of a `d`-dimensional lattice".

Formulas checked against rendered PDF pages on 2026-11-08 (RBB03 pp. 2–4).

## Model (each point is a reading choice listed in `ITEM.md`)

* **The lattice.** A site of the simple cubic lattice `ℤ^d` is a vector `Fin d → ℤ` (`Site d`).
  RBB03's `γ_d` (Eq. (5)) is the set of the `d` unit vectors; the source prints it for
  `d = 1, 2, 3`. Two sites are neighbouring lattice sites when one minus the other lies in `γ_d`
  (`lattice d`, Mathlib's `SimpleGraph.fromRel`). That this is distance `1` in the `ℓ¹` norm is a
  claim (`Lattice`).
* **The cluster** is a finite set `C : Finset (Site d)`, the qubits are the elements of `C` (the
  vertex type `{a // a ∈ C}` of VREG's registers), and its graph `clusterGraph C` is the lattice
  graph induced on `C`: `nbgh(a)` is the set of lattice neighbours of `a` that lie in `C` (RB01:
  "the sites of all qubits that interact with the qubit at site `a`"), and the edges are RBB03
  Eq. (22). RBB03 asks `C` to be connected (`IsCluster`); the claims hold, and are stated, for
  every finite `C`.
* **`S^{ab}`** is GRAPHSTATE's `cz a b` (`diag(1, 1, 1, -1)` on `a, b`); that it equals RBB03's
  Eq. (6) is a claim (`Entangler`). **`S^{(C)}`** (`entangler C`) is RBB03's Eq. (5) as printed:
  the product of the commuting `S^{ab}` over the pairs `(a, b)` of `C` with `b - a ∈ γ_d`
  (`latticePairs C`). That it is GRAPHSTATE's edge product `czProd` of the cluster's graph is a
  claim.
* **The cluster state** `|φ⟩_C` (`clusterState C`) is GRAPHSTATE's graph state of the cluster's
  graph, `S^{(C)} |+⟩_C` (RBB03 p. 4: "cluster states (1) are a particular case of graph states
  (21)"). `K^{(a)}` is GRAPHSTATE's correlation operator `corrOp` of that graph.
* **Eigenvalue bits** `κ` are functions `C → Fin 2` (addition modulo 2 is `Fin 2`'s), the sign
  `(-1)^{κ_a}` is `kSign κ a`, and `ClusterEqs C κ φ` says that `φ` obeys RBB03's eigenvalue
  equations (1) with the bits `κ`.
* **`⊗_{a∈C} (σ_z^{(a)})^{Δκ_a}`** (Eq. (14)) is `zFlip Δκ`, VREG's tensor product `siteProd` of
  the powers `σ_z^{Δκ_a}`. The representative `|φ_{κ}⟩_C` is `clusterStateOf C κ =
  zFlip κ |φ⟩_C`; its set of flipped sites `{a | κ_a = 1}` is `kSet κ`, GRAPHBASIS's label `W`.
-/

namespace QCertBench.CLUSTER

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS

noncomputable section

universe u

/-! ## The lattice `ℤ^d` and a cluster `C ⊆ ℤ^d` -/

/-- A site of the simple cubic lattice `ℤ^d` (RBB03 §I A, p. 2: "a connected subset of a simple
cubic lattice `ℤ^d` in `d ≥ 1` dimensions"): a vector of `d` integers. -/
abbrev Site (d : ℕ) : Type := Fin d → ℤ

/-- **RBB03's `γ_d`** (Eq. (5), p. 3): the `d` unit vectors of `ℤ^d`. The source prints
`γ_1 = {1}`, `γ_2 = {(1,0)ᵀ, (0,1)ᵀ}` and `γ_3 = {(1,0,0)ᵀ, (0,1,0)ᵀ, (0,0,1)ᵀ}`. -/
def gamma (d : ℕ) : Finset (Site d) :=
  Finset.univ.image fun i : Fin d => Pi.single i 1

/-- **The simple cubic lattice `ℤ^d`** as a graph: two sites `a, b` are neighbouring lattice sites
when `b - a ∈ γ_d` or `a - b ∈ γ_d` (Mathlib's `SimpleGraph.fromRel`, which makes the relation
symmetric and removes loops). -/
def lattice (d : ℕ) : SimpleGraph (Site d) :=
  SimpleGraph.fromRel fun a b => b - a ∈ gamma d

instance (d : ℕ) : DecidableRel (lattice d).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun a b : Site d => b - a ∈ gamma d).Adj)

/-- **The graph of the cluster `C`** (RBB03 Eq. (22), p. 4: `E_C = {(a, b) | a, b ∈ C,
b ∈ nbgh(a)}`): the lattice graph induced on `C`, on the vertex type `{a // a ∈ C}`. The
neighbourhood of `a` is `nbgh(a)`, the lattice neighbours of `a` in `C`. -/
def clusterGraph {d : ℕ} (C : Finset (Site d)) : SimpleGraph C :=
  (lattice d).comap Subtype.val

instance {d : ℕ} (C : Finset (Site d)) : DecidableRel (clusterGraph C).Adj :=
  fun a b => inferInstanceAs (Decidable ((lattice d).Adj a.1 b.1))

/-- **`C` is a cluster** (RBB03 §I A, p. 2: "a connected subset of a simple cubic lattice"): the
graph of `C` is connected. The claims of this item do not use it. -/
def IsCluster {d : ℕ} (C : Finset (Site d)) : Prop :=
  (clusterGraph C).Connected

/-- **The index set of RBB03 Eq. (5)**: the pairs `(a, b)` of sites of `C` with `b - a ∈ γ_d`. -/
def latticePairs {d : ℕ} (C : Finset (Site d)) : Finset (C × C) :=
  Finset.univ.filter fun p => (p.2 : Site d) - p.1 ∈ gamma d

/-- The `S^{ab} = U_ab` of any set of pairs commute pairwise (they are diagonal; GRAPHSTATE's
`czEdge_commute`), as `Finset.noncommProd` needs. -/
theorem cz_pairs_pairwise {V : Type u} [Fintype V] [DecidableEq V] (s : Finset (V × V)) :
    (s : Set (V × V)).Pairwise (Function.onFun Commute fun p => cz p.1 p.2) :=
  fun p _ q _ _ => czEdge_commute s(p.1, p.2) s(q.1, q.2)

/-- **The entangling transformation** `S^{(C)} = ∏_{a,b∈C | b-a∈γ_d} S^{ab}` (RBB03 Eq. (5),
p. 3), with `S^{ab}` GRAPHSTATE's `U_ab = cz a b` (Eq. (6)), as `Finset.noncommProd` over
`latticePairs C` (the `S^{ab}` commute: "all operations `S^{ab}` in `S` mutually commute"). -/
def entangler {d : ℕ} (C : Finset (Site d)) : VOp C :=
  (latticePairs C).noncommProd (fun p => cz p.1 p.2) (cz_pairs_pairwise _)

/-- **The cluster state** `|φ⟩_C` with all `κ_a = 0` (RBB03 Eqs. (5), (12)): GRAPHSTATE's graph
state `∏_{E_C} U_ab |+⟩^C` of the cluster's graph (RBB03 p. 4: cluster states are graph states of
the lattice). -/
def clusterState {d : ℕ} (C : Finset (Site d)) : VState C :=
  graphState (clusterGraph C)

/-! ## Eigenvalue bits and phase flips -/

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- **The eigenvalue `(-1)^{κ_a}`** (RBB03 Eq. (1)) for the binary parameters
`κ : V → {0, 1}` (here `Fin 2`). -/
def kSign (κ : V → Fin 2) (a : V) : ℂ :=
  (-1) ^ (κ a : ℕ)

omit [DecidableEq V] in
/-- The sites where `κ_a = 1`: GRAPHBASIS's label `W ⊆ V` of the eigenvalue bits `κ`. -/
def kSet (κ : V → Fin 2) : Finset V :=
  Finset.univ.filter fun a => κ a = 1

/-- **`⊗_{a∈V} (σ_z^{(a)})^{Δκ_a}`** (RBB03 Eq. (14)): VREG's tensor product of `σ_z^{Δκ_a}` over
the sites. -/
def zFlip (Δκ : V → Fin 2) : VOp V :=
  siteProd fun a => pauliZMat ^ (Δκ a : ℕ)

/-- **RBB03's eigenvalue equations (1)** with the bits `κ` (p. 2):
`K^{(a)} φ = (-1)^{κ_a} φ` for all `a ∈ C`, with `K^{(a)}` GRAPHSTATE's correlation operator of the
cluster's graph. -/
def ClusterEqs {d : ℕ} (C : Finset (Site d)) (κ : C → Fin 2) (φ : VState C) : Prop :=
  ∀ a : C, vact (corrOp (clusterGraph C) a) φ = kSign κ a • φ

/-- **The representative cluster state** `|φ_{κ}⟩_C = ⊗_{a∈C} (σ_z^{(a)})^{κ_a} |φ⟩_C` (RBB03
Eq. (14) applied to `|φ⟩_C`, whose bits are `0`). -/
def clusterStateOf {d : ℕ} (C : Finset (Site d)) (κ : C → Fin 2) : VState C :=
  vact (zFlip κ) (clusterState C)

end

end QCertBench.CLUSTER
