import QCertBench.EWUNBOUNDED.Model

/-!
# EWUNBOUNDED: the statement (VMDB06 Theorem 1, VDMB07 Theorem 5, with the cited grid bound as a hypothesis)

Item `EWUNBOUNDED` (`items/EWUNBOUNDED/ITEM.md`), library block `ewunbounded`. The definitions are in
`QCertBench.EWUNBOUNDED.Model` and items UNIVRESOURCE, ENTWIDTH, RANKWIDTH, CLUSTER.

* `ClusterBound` (VDMB07 Theorems 1 and 3, the part of Theorem 5's argument proved in the sources): for a universal
  resource `Ψ`, `E_wd(Ψ) = E*_wd ≥ E_wd(|C_{k×k}⟩)` for every `k ≥ 1`, and `χ_wd(Ψ) ≥ E_wd(Ψ)` (Eq. (15)).
* `GridWidth` (VDMB07 p. 24, VMDB06 p. 3, with item EWRANKWIDTH): `E_wd(|C_{k×k}⟩) = χ_wd(|C_{k×k}⟩) = rwd` of the
  `k × k` cluster graph.
* `Theorem5` (VDMB07 Theorem 5; VMDB06 Theorem 1), **if** the rank-width of the `k × k` cluster graphs is unbounded
  (`GridUnbounded`, cited, issue MBR-3): every universal resource has `E_wd(Ψ) = χ_wd(Ψ) = ∞`.
* `NotUniversal` (Theorem 5's "Hence"), under the same hypothesis: a resource with bounded `E_wd` or `χ_wd` is not
  universal.
* `BoundedRankWidth` (VDMB07's example after Theorem 5; VMDB06 p. 3), under the same hypothesis: a family of graph
  states whose graphs have bounded rank-width is not universal.

Not claimed (`ITEM.md`): `GridUnbounded` itself and the bounds it comes from (VMDB06's `log₂(k + 2) − 1` through
Golumbic–Rotics and Oum; VDMB07's `l − 1`, an Oum private communication): a scope exclusion with a cited dependency;
the bounded rank-width of the listed graph families (trees, cycles, cographs, distance-hereditary graphs, bounded
tree- or clique-width, 1D clusters, GHZ), all cited (MBR-3).
-/

namespace QCertBench.EWUNBOUNDED

open QCertBench.CIRCUIT QCertBench.GRAPHSTATE QCertBench.CLUSTER QCertBench.UNIVRESOURCE

/-- **The proved part of VDMB07 Theorem 5's argument** (Theorems 1 and 3, Eq. (15), p. 24; VMDB06 p. 3): for a
universal resource `Ψ` of states on at least one qubit each, `E_wd(Ψ) = E*_wd`, `E_wd(|C_{k×k}⟩) ≤ E_wd(Ψ)` for every
`k ≥ 1`, and `E_wd(Ψ) ≤ χ_wd(Ψ)`. -/
def ClusterBound : Prop :=
  ∀ (ι : Type) (Ψ : ι → Σ N : ℕ, State N), (∀ i, 1 ≤ (Ψ i).1 ∧ ‖(Ψ i).2‖ = 1) → IsUniversal Ψ →
    supOn ENTWIDTH.ewd Ψ = supAll ENTWIDTH.ewd ∧
      (∀ k : ℕ, 1 ≤ k → ((ENTWIDTH.ewd _ (clusterSq k) : ℝ) : EReal) ≤ supOn ENTWIDTH.ewd Ψ) ∧
      supOn ENTWIDTH.ewd Ψ ≤ supOn chwd Ψ

/-- **The widths of the `k × k` cluster state** (VDMB07 p. 24: "the entropic entanglement width of a graph state is
equal to the rank width of the underlying graph", with item EWRANKWIDTH): `E_wd(|C_{k×k}⟩) = χ_wd(|C_{k×k}⟩)` is the
rank-width of item CLUSTER's `k × k` cluster graph. -/
def GridWidth : Prop :=
  ∀ k : ℕ, ENTWIDTH.ewd _ (clusterSq k) = (RANKWIDTH.rankWidth (clusterGraph (sq k)) : ℝ) ∧
    chwd _ (clusterSq k) = (RANKWIDTH.rankWidth (clusterGraph (sq k)) : ℝ)

/-- **VDMB07 Theorem 5** (p. 24; VMDB06 Theorem 1, p. 3), with its cited step as a hypothesis: if the rank-width of the
`k × k` cluster graphs is unbounded, then every universal resource `Ψ` (states on at least one qubit each) has
`E_wd(Ψ) = χ_wd(Ψ) = ∞`. -/
def Theorem5 : Prop :=
  GridUnbounded → ∀ (ι : Type) (Ψ : ι → Σ N : ℕ, State N), (∀ i, 1 ≤ (Ψ i).1 ∧ ‖(Ψ i).2‖ = 1) →
    IsUniversal Ψ → supOn ENTWIDTH.ewd Ψ = ⊤ ∧ supOn chwd Ψ = ⊤

/-- **VDMB07 Theorem 5's "Hence"** (p. 24), with its cited step as a hypothesis: if the rank-width of the `k × k`
cluster graphs is unbounded, a resource (states on at least one qubit each) with bounded `E_wd` or bounded `χ_wd` is
not a universal resource. -/
def NotUniversal : Prop :=
  GridUnbounded → ∀ (ι : Type) (Ψ : ι → Σ N : ℕ, State N), (∀ i, 1 ≤ (Ψ i).1 ∧ ‖(Ψ i).2‖ = 1) →
    (supOn ENTWIDTH.ewd Ψ < ⊤ ∨ supOn chwd Ψ < ⊤) → ¬ IsUniversal Ψ

/-- **Graph-state resources of bounded rank-width** (VDMB07's example after Theorem 5, p. 25; VMDB06 p. 3), with the
cited step as a hypothesis: if the rank-width of the `k × k` cluster graphs is unbounded, a family of graph states
`|G_i⟩` on `N_i ≥ 1` qubits with `rwd(G_i) ≤ r` for all `i` is not a universal resource. -/
def BoundedRankWidth : Prop :=
  GridUnbounded → ∀ (ι : Type) (N : ι → ℕ) (G : ∀ i, SimpleGraph (Fin (N i))) [∀ i, DecidableRel (G i).Adj]
    (r : ℕ), (∀ i, 1 ≤ N i) → (∀ i, RANKWIDTH.rankWidth (G i) ≤ r) →
      ¬ IsUniversal fun i => (⟨N i, graphState (G i)⟩ : Σ N : ℕ, State N)

/-- **The statement of item `EWUNBOUNDED`.** -/
def Statement : Prop :=
  ClusterBound ∧ GridWidth ∧ Theorem5 ∧ NotUniversal ∧ BoundedRankWidth

end QCertBench.EWUNBOUNDED
