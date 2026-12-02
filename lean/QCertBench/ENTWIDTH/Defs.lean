import QCertBench.UNIVRESOURCE.Model
import QCertBench.DENSITY.Model

/-!
# ENTWIDTH: entanglement width and χ-width (definitions)

Item `ENTWIDTH` (`items/ENTWIDTH/ITEM.md`), library block `entwidth` (family MBRES). This file only defines;
`QCertBench.ENTWIDTH.Statement` states the item's claims. Every definition below is part of the frozen statement.

## Source

M. Van den Nest, W. Dür, A. Miyake, H. J. Briegel, *Fundamentals of universality in one-way quantum computation*,
arXiv:quant-ph/0702116v2 (`VDMB07`), §5.2.1, Eqs. (12)–(15) and Fig. 1 (pp. 22–23). Checked on rendered pages
(2026-11-13). VDVB07 (arXiv:quant-ph/0608060v1, §II A, Eqs. (1)–(4), pp. 2–3) gives the same definitions.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Subcubic trees** (`SubcubicTree`). VDMB07: "a tree such that every vertex has exactly 1 or 3 incident edges",
  with exactly `N` leaves identified with the qubits. Such a tree, cut at any one edge `e₀`, falls into two rooted
  trees in which every vertex that is not a leaf has exactly two children: two rooted full binary trees (`BTree`),
  whose leaves are the leaves of the tree. Conversely, two rooted full binary trees whose leaves are the qubits, each
  once, with their roots joined by an edge `e₀`, form a subcubic tree with these leaves. A `SubcubicTree V` is such a
  pair; different pairs may give the same tree, which does not change the minimum in Eq. (12). There is no subcubic
  tree with fewer than two leaves, and no pair either.
* **Edge cuts** (`SubcubicTree.cuts`). Deleting `e₀` leaves the leaves of the two binary trees; deleting the edge from a
  vertex `x` to its parent leaves the leaves below `x` and the rest. Each edge is recorded by one side `A^e_T` of its
  bipartition: the leaves of the first tree for `e₀`, and the leaves below `x` for the edge above `x`. Every edge is
  counted, leaf edges included.
* **Reduced states and entropies** (`cutState`, `entropy`, `cutEntropy`, `cutRank`). `ρ_A = Tr_B |ψ⟩⟨ψ|` is VREG's
  partial trace after the split `splitEquiv A` (as in item SCHMIDTGRAPH's `rhoA`). `E_{A,B}(|ψ⟩) = −Tr(ρ_A log₂ ρ_A)`
  is `−Σ_λ λ log₂ λ` over the eigenvalues of `ρ_A` (with `0 log₂ 0 = 0`), and the Schmidt rank `χ_{A,B}(|ψ⟩)` is
  `rank ρ_A` (VDMB07: "`χ_{A,B}(|ψ⟩) = rank(ρ_A)`").
* **Widths** (`entWidth`, Eq. (12); `chiWidth`, Eq. (13)). The maximum over the edges of a tree is a maximum over a
  finite nonempty set; the minimum over the trees is an infimum in `ℝ`. Over fewer than two qubits there is no tree,
  and the infimum over the empty family is `0` (issue MBR-2: the source leaves one-qubit states undefined; Oum's
  convention gives `0`).
-/

namespace QCertBench.ENTWIDTH

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.DENSITY

noncomputable section

/-! ## Subcubic trees -/

/-- **A rooted full binary tree** with leaves labelled in `α`: a leaf, or a vertex with two children. -/
inductive BTree (α : Type) : Type
  | leaf (a : α) : BTree α
  | node (l r : BTree α) : BTree α

namespace BTree

variable {α : Type}

/-- The labels of the leaves, from left to right. -/
def leaves : BTree α → List α
  | .leaf a => [a]
  | .node l r => l.leaves ++ r.leaves

/-- The subtrees rooted at the vertices other than the root: each is the part below one edge (the edge from its root
to its parent). -/
def lower : BTree α → List (BTree α)
  | .leaf _ => []
  | .node l r => (l :: l.lower) ++ (r :: r.lower)

end BTree

/-- **A subcubic tree whose leaves are the elements of `V`** (VDMB07 §5.2.1: every vertex has exactly 1 or 3
incident edges, and the leaves are identified with the qubits), given by cutting it at one edge `e₀`: the two rooted
full binary trees `left` and `right` on the two sides of `e₀`, with every element of `V` the label of exactly one
leaf. -/
structure SubcubicTree (V : Type) where
  left : BTree V
  right : BTree V
  nodup : (left.leaves ++ right.leaves).Nodup
  complete : ∀ v, v ∈ left.leaves ++ right.leaves

namespace SubcubicTree

variable {V : Type} [DecidableEq V]

/-- **The edge cuts** `A^e_T`, one side of the bipartition `(A^e_T, B^e_T)` for each edge `e` of the tree: the leaves
of `left` for `e₀`, and the leaves below `x` for the edge from a vertex `x ≠` the roots to its parent. -/
def cuts (T : SubcubicTree V) : Finset (Finset V) :=
  insert T.left.leaves.toFinset
    (((T.left.lower ++ T.right.lower).map fun s => s.leaves.toFinset).toFinset)

lemma cuts_nonempty (T : SubcubicTree V) : T.cuts.Nonempty :=
  Finset.insert_nonempty _ _

/-- `max_{e ∈ T} f(A^e_T)`: the maximum of `f` over the edge cuts of `T`. -/
def maxCut (T : SubcubicTree V) (f : Finset V → ℝ) : ℝ :=
  T.cuts.sup' T.cuts_nonempty f

end SubcubicTree

/-! ## Reduced states, entropy and Schmidt rank across a cut -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **`ρ_A = Tr_B |ψ⟩⟨ψ|`** for the cut `(A, V ∖ A)`: VREG's partial trace over `B = V ∖ A` after the split
`splitEquiv A` (item SCHMIDTGRAPH's `rhoA` for any vector). -/
def cutState (A : Finset V) (ψ : VState V) : VOp {a // a ∈ A} :=
  ptraceR (relabelOp (splitEquiv A).symm (ketbra ψ))

/-- **The von Neumann entropy in bits**, `−Tr(ρ log₂ ρ) = −Σ_λ λ log₂ λ` over the eigenvalues `λ` of a Hermitian
`ρ` (`0 log₂ 0 = 0`, as `Real.logb 2 0 = 0`); `0` for a matrix that is not Hermitian (never used: `ρ_A` is
Hermitian). -/
def entropy {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  if h : ρ.IsHermitian then -∑ i, h.eigenvalues i * Real.logb 2 (h.eigenvalues i) else 0

/-- **`E_{A,B}(|ψ⟩) = −Tr(ρ_A log₂ ρ_A)`** (VDMB07 §5.2.1), the bipartite entanglement entropy of `|ψ⟩` across
`(A, V ∖ A)`. -/
def cutEntropy (A : Finset V) (ψ : VState V) : ℝ :=
  entropy (cutState A ψ)

/-- **`χ_{A,B}(|ψ⟩) = rank(ρ_A)`** (VDMB07 §5.2.1), the Schmidt rank of `|ψ⟩` across `(A, V ∖ A)`. -/
def cutRank (A : Finset V) (ψ : VState V) : ℕ :=
  (cutState A ψ).rank

/-! ## The widths -/

/-- **The entropic entanglement width** (VDMB07 Eq. (12)): `E_wd(|ψ⟩) = min_T max_{e ∈ T} E_{A^e_T, B^e_T}(|ψ⟩)`,
the minimum over the subcubic trees `T` whose leaves are the qubits. -/
def entWidth (ψ : VState V) : ℝ :=
  ⨅ T : SubcubicTree V, T.maxCut fun A => cutEntropy A ψ

/-- **The Schmidt-rank width, or χ-width** (VDMB07 Eq. (13)):
`χ_wd(|ψ⟩) = min_T max_{e ∈ T} log₂ χ_{A^e_T, B^e_T}(|ψ⟩)`. -/
def chiWidth (ψ : VState V) : ℝ :=
  ⨅ T : SubcubicTree V, T.maxCut fun A => Real.logb 2 (cutRank A ψ)

/-- `E_wd` on `n`-qubit vectors, for every `n` (the form of a functional in item UNIVRESOURCE's (P1)). -/
def ewd (n : ℕ) (ψ : State n) : ℝ :=
  entWidth (V := Fin n) ψ

end

end QCertBench.ENTWIDTH
