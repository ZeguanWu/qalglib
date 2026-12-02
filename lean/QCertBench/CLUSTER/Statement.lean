import QCertBench.CLUSTER.Model

/-!
# CLUSTER: cluster states (statement)

Item `CLUSTER` (`items/CLUSTER/ITEM.md`), library block `cluster`. The definitions are in
`QCertBench.CLUSTER.Model` (and GRAPHBASIS's, GRAPHSTATE's and VREG's `Model.lean`), whose headers
record the model. This file states; it proves nothing. `QCertBench.CLUSTER.Main` proves
`statement : Statement`.

## What is stated

The block: (D) a cluster state is the graph state of a lattice: for a connected set `C ⊆ ℤ^d`
whose edges join lattice neighbours, `|φ_{κ}⟩_C` satisfies `K^{(a)} |φ_{κ}⟩_C = (-1)^{κ_a}
|φ_{κ}⟩_C` for all `a ∈ C`, with `K^{(a)} = σ_x^{(a)} ⊗_{b∈nbgh(a)} σ_z^{(b)}` and
`κ_a ∈ {0, 1}` (RBB03 Eqs. (1)–(2)). (T) For each `κ` the state is unique up to a global phase
(pp. 2–3). `S^{(C)} |+⟩_C`, with `S^{(C)} = ∏ S^{ab}` the product of the controlled-`Z` gates
`S^{ab} = ½(1 + σ_z^{(a)} + σ_z^{(b)} - σ_z^{(a)} σ_z^{(b)})` over the lattice edges, has `κ ≡ 0`
(Eqs. (5)–(12)), and `⊗_a (σ_z^{(a)})^{Δκ_a} |φ_{κ}⟩ = |φ_{κ+Δκ}⟩` (Eq. (14)).

* `Lattice`: the printed `γ_1, γ_2, γ_3`; lattice neighbours are the sites at `ℓ¹` distance `1`;
  the cluster's graph is the lattice graph induced on `C`; Eq. (5)'s pairs `b - a ∈ γ_d` give each
  edge of Eq. (22) exactly once.
* `Entangler`: Eq. (6) and the sentence before it (`|1⟩_a|1⟩_b` acquires the phase `π`, the other
  basis states none) for GRAPHSTATE's `U_ab`; the `S^{ab}` commute; `S^{(C)}` of Eq. (5) is
  GRAPHSTATE's edge product of the cluster's graph, and `S^{(C)}|+⟩_C` is the cluster state.
* `Conjugations`: Eqs. (8)–(10).
* `ClusterStabilizer`: Eq. (2) for the cluster's graph, `σ_x^{(a)}|+⟩_C = |+⟩_C`, Eq. (11), Eq. (7)
  and Eq. (12): `|φ⟩_C` is a unit vector that obeys (1) with `κ ≡ 0`.
* `Uniqueness` (pp. 2–3): vectors that obey (1) with different `κ` are orthogonal; for each `κ`
  the representative `|φ_{κ}⟩_C` obeys (1) with `κ`; every vector that obeys (1) with `κ` is a
  multiple of it, and two unit vectors that obey (1) with the same `κ` are the same up to a global
  phase; the `2^{|C|}` representatives form an orthonormal basis.
* `PhaseFlips`: Eq. (13), and Eq. (14) as an operator identity, for any vector that obeys (1), for
  the representatives, and up to a global phase for unit vectors.
* `GraphBasisBridge`: `κ ↦ {a | κ_a = 1}` is a bijection onto GRAPHBASIS's labels `W ⊆ V`, under
  which `(-1)^{κ_a}`, `⊗_a σ_z^{κ_a}` and `|φ_{κ}⟩_C` are GRAPHBASIS's `(-1)^{W_a}`, `σ_z^W` and
  `|W⟩_G`.

Each claim is stated for every `d` and every finite `C ⊆ ℤ^d`; RBB03's connectedness of `C`
(`IsCluster`) is not used by any of them (`ITEM.md`, R3).
-/

namespace QCertBench.CLUSTER

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS
open scoped InnerProductSpace

noncomputable section

universe u

/-- **The lattice and the cluster's graph** (RBB03 §I A, pp. 2–4). RBB03's `γ_d` for `d = 1, 2, 3`
as printed below Eq. (5); two sites of `ℤ^d` are neighbouring lattice sites exactly when their
`ℓ¹` distance is `1`; the cluster's graph joins two sites of `C` exactly when they are lattice
neighbours (so `nbgh(a)` in Eq. (2) is the set of lattice neighbours of `a` in `C`); and the pairs
`(a, b)` of Eq. (5), `a, b ∈ C`, `b - a ∈ γ_d`, give the edges `{a, b}` of Eq. (22), each edge
exactly once. -/
def Lattice : Prop :=
  gamma 1 = {![1]} ∧ gamma 2 = {![1, 0], ![0, 1]} ∧
    gamma 3 = {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} ∧
    ∀ d : ℕ,
      (∀ a b : Site d, (lattice d).Adj a b ↔ ∑ i, |a i - b i| = 1) ∧
      ∀ C : Finset (Site d),
        (∀ a b : C, (clusterGraph C).Adj a b ↔ (lattice d).Adj (a : Site d) (b : Site d)) ∧
        Set.InjOn (fun p : C × C => s(p.1, p.2)) (latticePairs C : Set (C × C)) ∧
        (latticePairs C).image (fun p : C × C => s(p.1, p.2)) = (clusterGraph C).edgeFinset

/-- **The entangling transformation** (RBB03 Eqs. (5)–(6), p. 3). For two distinct qubits `a, b`,
GRAPHSTATE's `U_ab` is RBB03's `S^{ab} = ½(1 + σ_z^{(a)} + σ_z^{(b)} - σ_z^{(a)} ⊗ σ_z^{(b)})`
(Eq. (6)), and it is the transformation under which "`|1⟩_a ⊗ |1⟩_b` acquires a phase of `π` …
while the remaining states … acquire no phase". The `S^{ab}` of Eq. (5) mutually commute; the
product `S^{(C)}` of Eq. (5) is GRAPHSTATE's `∏_{E} U_ab` of the cluster's graph, so
`S^{(C)} |+⟩_C` is the cluster state `|φ⟩_C`. -/
def Entangler : Prop :=
  (∀ (V : Type u) [Fintype V] [DecidableEq V] (a b : V), a ≠ b →
      cz a b = (1 / 2 : ℂ) • (1 + onSite a pauliZMat + onSite b pauliZMat -
        onSite a pauliZMat * onSite b pauliZMat) ∧
      ∀ x : VQubits V, vact (cz a b) (vket x) =
        (if x a = 1 ∧ x b = 1 then Complex.exp ((Real.pi : ℂ) * Complex.I) else 1) • vket x) ∧
    ∀ (d : ℕ) (C : Finset (Site d)),
      (∀ p ∈ latticePairs C, ∀ q ∈ latticePairs C, Commute (cz p.1 p.2) (cz q.1 q.2)) ∧
      entangler C = czProd (clusterGraph C) ∧
      vact (entangler C) (prodState fun _ => plus) = clusterState C

/-- **RBB03 Eqs. (8)–(10)** (p. 3). For distinct qubits `a, b`:
`S^{ab} σ_x^{(a)} S^{ab†} = σ_x^{(a)} ⊗ σ_z^{(b)}`, `S^{ab} σ_x^{(b)} S^{ab†} = σ_z^{(a)} ⊗ σ_x^{(b)}`,
`S^{ab} σ_x^{(c)} S^{ab†} = σ_x^{(c)}` for `c ∉ {a, b}`, and `S^{ab} σ_z^{(d)} S^{ab†} = σ_z^{(d)}`
for every `d`. -/
def Conjugations : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (a b : V), a ≠ b →
    cz a b * onSite a pauliXMat * (cz a b)ᴴ = onSite a pauliXMat * onSite b pauliZMat ∧
    cz a b * onSite b pauliXMat * (cz a b)ᴴ = onSite a pauliZMat * onSite b pauliXMat ∧
    (∀ c : V, c ≠ a → c ≠ b → cz a b * onSite c pauliXMat * (cz a b)ᴴ = onSite c pauliXMat) ∧
    ∀ c : V, cz a b * onSite c pauliZMat * (cz a b)ᴴ = onSite c pauliZMat

/-- **`S^{(C)} |+⟩_C` has `κ ≡ 0`** (RBB03 Eqs. (2), (7), (11), (12), p. 3). For every finite
`C ⊆ ℤ^d`: `K^{(a)} = σ_x^{(a)} ⊗_{b∈nbgh(a)} σ_z^{(b)}` (Eq. (2)); `σ_x^{(a)} |+⟩_C = |+⟩_C`;
`S σ_x^{(a)} S† = K^{(a)}` (Eq. (11)); `|φ⟩_C = S σ_x^{(a)} S† |φ⟩_C` (Eq. (7)); and the cluster
state `|φ⟩_C = S |+⟩_C` is a unit vector that obeys the eigenvalue equations (1) with `κ_a = 0`
for all `a ∈ C` (Eq. (12)). -/
def ClusterStabilizer : Prop :=
  ∀ (d : ℕ) (C : Finset (Site d)),
    (∀ a : C, corrOp (clusterGraph C) a =
      onSite a pauliXMat * onSet ((clusterGraph C).neighborFinset a) pauliZMat) ∧
    (∀ a : C, vact (onSite a pauliXMat) (prodState fun _ => plus) = prodState fun _ => plus) ∧
    (∀ a : C, entangler C * onSite a pauliXMat * (entangler C)ᴴ = corrOp (clusterGraph C) a) ∧
    (∀ a : C, clusterState C =
      vact (entangler C * onSite a pauliXMat * (entangler C)ᴴ) (clusterState C)) ∧
    ‖clusterState C‖ = 1 ∧
    ClusterEqs C 0 (clusterState C)

/-- **Each cluster state is unique up to a global phase** (RBB03 pp. 2–3). For every finite
`C ⊆ ℤ^d`: two vectors that obey the eigenvalue equations (1) with different bits `κ ≠ κ'` are
orthogonal; for each `κ` the representative `|φ_{κ}⟩_C` is a unit vector that obeys (1) with `κ`;
every vector that obeys (1) with `κ` is a multiple of it; two unit vectors that obey (1) with the
same `κ` "are the same modulo a possible global phase"; and the `2^{|C|}` representatives "form a
basis … of the `|C|`-qubit Hilbert space", an orthonormal one. -/
def Uniqueness : Prop :=
  ∀ (d : ℕ) (C : Finset (Site d)),
    (∀ (κ κ' : C → Fin 2) (φ ψ : VState C), κ ≠ κ' → ClusterEqs C κ φ → ClusterEqs C κ' ψ →
      ⟪ψ, φ⟫_ℂ = 0) ∧
    (∀ κ : C → Fin 2, ClusterEqs C κ (clusterStateOf C κ) ∧ ‖clusterStateOf C κ‖ = 1) ∧
    (∀ (κ : C → Fin 2) (φ : VState C), ClusterEqs C κ φ → ∃ c : ℂ, φ = c • clusterStateOf C κ) ∧
    (∀ (κ : C → Fin 2) (φ ψ : VState C), ‖φ‖ = 1 → ‖ψ‖ = 1 → ClusterEqs C κ φ →
      ClusterEqs C κ ψ → VEqUpToPhase φ ψ) ∧
    (∃ b : OrthonormalBasis (C → Fin 2) ℂ (VState C), ⇑b = clusterStateOf C) ∧
    Fintype.card (C → Fin 2) = 2 ^ C.card

/-- **Changing the bits `κ` by phase flips** (RBB03 Eqs. (13)–(14), p. 3). For every finite
`C ⊆ ℤ^d`: `σ_z^{(a)} K^{(b)} σ_z^{(a)†} = (-1)^{δ_{a,b}} K^{(b)}` (Eq. (13)); with addition of the
bits modulo 2, `⊗_a (σ_z^{(a)})^{Δκ_a} ⊗_a (σ_z^{(a)})^{κ_a} = ⊗_a (σ_z^{(a)})^{κ_a + Δκ_a}`; if
`φ` obeys (1) with `κ`, then `⊗_a (σ_z^{(a)})^{Δκ_a} φ` obeys (1) with `κ + Δκ` (Eq. (14));
`⊗_a (σ_z^{(a)})^{Δκ_a} |φ_{κ}⟩_C = |φ_{κ+Δκ}⟩_C` for the representatives (Eq. (14) as printed);
and for unit vectors `φ` with `κ` and `ψ` with `κ + Δκ`, `⊗_a (σ_z^{(a)})^{Δκ_a} φ` is `ψ` up to a
global phase. -/
def PhaseFlips : Prop :=
  ∀ (d : ℕ) (C : Finset (Site d)),
    (∀ a b : C, onSite a pauliZMat * corrOp (clusterGraph C) b * (onSite a pauliZMat)ᴴ =
      (-1 : ℂ) ^ (if a = b then 1 else 0) • corrOp (clusterGraph C) b) ∧
    (∀ κ Δκ : C → Fin 2, zFlip Δκ * zFlip κ = zFlip (κ + Δκ)) ∧
    (∀ (κ Δκ : C → Fin 2) (φ : VState C), ClusterEqs C κ φ →
      ClusterEqs C (κ + Δκ) (vact (zFlip Δκ) φ)) ∧
    (∀ κ Δκ : C → Fin 2, vact (zFlip Δκ) (clusterStateOf C κ) = clusterStateOf C (κ + Δκ)) ∧
    ∀ (κ Δκ : C → Fin 2) (φ ψ : VState C), ‖φ‖ = 1 → ‖ψ‖ = 1 → ClusterEqs C κ φ →
      ClusterEqs C (κ + Δκ) ψ → VEqUpToPhase (vact (zFlip Δκ) φ) ψ

/-- **RBB03's bits `κ` are GRAPHBASIS's labels `W`** (the library edge `cluster → graphbasis`:
"changing the eigenvalue bits `κ` by `σ_z` flips moves through the graph-state basis"). The map
`κ ↦ {a | κ_a = 1}` is a bijection from the bits onto the subsets `W ⊆ V`; under it
`(-1)^{κ_a} = (-1)^{W_a}` and `⊗_a (σ_z^{(a)})^{κ_a} = σ_z^W` (VREG's `onSet`); and the
representative `|φ_{κ}⟩_C` is GRAPHBASIS's `|W⟩_G` for the cluster's graph. -/
def GraphBasisBridge : Prop :=
  (∀ (V : Type u) [Fintype V] [DecidableEq V],
    Function.Bijective (kSet : (V → Fin 2) → Finset V) ∧
    ∀ κ : V → Fin 2, kSign κ = wSign (kSet κ) ∧ zFlip κ = onSet (kSet κ) pauliZMat) ∧
    ∀ (d : ℕ) (C : Finset (Site d)) (κ : C → Fin 2),
      clusterStateOf C κ = graphBasis (clusterGraph C) (kSet κ)

/-- The statement of item `CLUSTER`. -/
def Statement : Prop :=
  Lattice ∧ Entangler.{u} ∧ Conjugations.{u} ∧ ClusterStabilizer ∧ Uniqueness ∧ PhaseFlips ∧
    GraphBasisBridge.{u}

end

end QCertBench.CLUSTER
