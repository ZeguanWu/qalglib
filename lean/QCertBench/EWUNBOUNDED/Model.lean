import QCertBench.UNIVRESOURCE.Model
import QCertBench.ENTWIDTH.Defs
import QCertBench.RANKWIDTH.Defs
import QCertBench.CLUSTER.Model

/-!
# EWUNBOUNDED: universal resources need unbounded entanglement width (definitions)

Item `EWUNBOUNDED` (`items/EWUNBOUNDED/ITEM.md`), library block `ewunbounded` (family MBRES). This file only defines;
`QCertBench.EWUNBOUNDED.Statement` states the item's claims. Every definition below is part of the frozen statement.
Universal resources, `≥_LOCC`, type II monotones and `E*`, `E(Ψ)` are item UNIVRESOURCE's; `E_wd`, `χ_wd` and `ewd`
are item ENTWIDTH's; rank-width is item RANKWIDTH's; cluster states are item CLUSTER's.

## Sources

* M. Van den Nest, A. Miyake, W. Dür, H. J. Briegel, *Universal resources for measurement-based quantum computation*,
  arXiv:quant-ph/0604010v2 (`VMDB06`), p. 3: `E_wd(|C_{k×k}⟩) ≥ log₂(k + 2) − 1` and Theorem 1.
* M. Van den Nest, W. Dür, A. Miyake, H. J. Briegel, *Fundamentals of universality in one-way quantum computation*,
  arXiv:quant-ph/0702116v2 (`VDMB07`), §5.2, pp. 24–25: Theorem 5 and the example after it.
Checked on rendered pages (VMDB06 p. 3, VDMB07 p. 24) on 2026-11-14.

## Model (each point is a reading choice listed in `ITEM.md`)

* **The `k × k` cluster state** `|C_{k×k}⟩` (`clusterSq`): item CLUSTER's cluster state of the square
  `{0, …, k−1}² ⊂ ℤ²` (`sq`), which is the graph state of the lattice graph on the square (`clusterGraph`), with its
  qubits numbered `0, …, k² − 1` in some order (`Finset.equivFin`), so that it is an `N`-qubit state of item
  UNIVRESOURCE's form. `gridGraph k` is the square's lattice graph on these numbers.
* **`χ_wd` on `n`-qubit vectors** (`chwd`), as item ENTWIDTH's `ewd` for `E_wd`.
* **The cited step** (`GridUnbounded`; issue MBR-3): the rank-width of the `k × k` cluster graphs is unbounded. VMDB06
  derives it from Golumbic–Rotics (clique-width `k + 1`) and Oum (`rwd ≥ log₂(cwd + 1) − 1`); VDMB07 from an Oum
  private communication (`rwd ≥ l − 1` for the `(2l + 1) × (2l + 1)` grid). Neither proves it; it is a hypothesis of the
  claims that rest on it, never asserted.
-/

namespace QCertBench.EWUNBOUNDED

open QCertBench.CIRCUIT QCertBench.VREG QCertBench.GRAPHSTATE QCertBench.CLUSTER

noncomputable section

/-- **The `k × k` square** `{0, …, k−1}² ⊂ ℤ²` (VMDB06's `C_{k×k}`). -/
def sq (k : ℕ) : Finset (Site 2) :=
  (Finset.range k ×ˢ Finset.range k).image fun p => ![(p.1 : ℤ), (p.2 : ℤ)]

/-- **The lattice graph of the `k × k` square** on the qubit numbers `0, …, |C| − 1`: item CLUSTER's `clusterGraph`
of `sq k`, with the sites numbered by `Finset.equivFin`. -/
def gridGraph (k : ℕ) : SimpleGraph (Fin (sq k).card) :=
  (clusterGraph (sq k)).comap (sq k).equivFin.symm

instance (k : ℕ) : DecidableRel (gridGraph k).Adj := fun a b =>
  inferInstanceAs (Decidable ((clusterGraph (sq k)).Adj ((sq k).equivFin.symm a) ((sq k).equivFin.symm b)))

/-- **The `k × k` cluster state** `|C_{k×k}⟩` (VMDB06 p. 3): the graph state of `gridGraph k`, which is item CLUSTER's
`clusterState (sq k)` (the graph state of `clusterGraph (sq k)`) with its qubits numbered. -/
def clusterSq (k : ℕ) : State (sq k).card :=
  graphState (gridGraph k)

/-- **`χ_wd` on `n`-qubit vectors** (VDMB07 Eq. (13); item ENTWIDTH's `chiWidth` on `Fin n`). -/
def chwd (n : ℕ) (ψ : State n) : ℝ :=
  ENTWIDTH.chiWidth (V := Fin n) ψ

/-- **The cited step** (issue MBR-3; VMDB06 p. 3 and VDMB07 p. 24 cite it): the rank-width of the `k × k` cluster graphs
is unbounded. A hypothesis of the claims that rest on it; never asserted. -/
def GridUnbounded : Prop :=
  ∀ r : ℕ, ∃ k : ℕ, r ≤ RANKWIDTH.rankWidth (clusterGraph (sq k))

end

end QCertBench.EWUNBOUNDED
