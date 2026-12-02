import QCertBench.ENTWIDTH.Defs

/-!
# BOUNDEDSIM: tree tensor networks (definitions)

Item `BOUNDEDSIM` (`items/BOUNDEDSIM/ITEM.md`), library block `boundedsim` (family MBRES). This file only defines;
`QCertBench.BOUNDEDSIM.Statement` states the item's claim. Every definition below is part of the frozen statement.

## Source

M. Van den Nest, W. Dür, G. Vidal, H. J. Briegel, *Classical simulation versus universality in measurement based
quantum computation*, arXiv:quant-ph/0608060v1 (`VDVB07`), §III A, Eqs. (11)–(18) and the definitions after them,
pp. 5–6; §III B, Theorem 3, Eq. (19) and its proof, pp. 7–9. Checked on rendered pages (2026-11-14).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Qubits and labels.** The parties are the qubits `V` (item VREG's `VQubits V = V → Fin 2`); a state is a vector of
  `VState V`. Vectors on a subset of the qubits are functions of the full label `x : V → Fin 2` that depend only on the
  labels in that subset (`DependsOn`); the pointwise product of two such functions on disjoint subsets is their tensor
  product.
* **Subcubic trees** are item ENTWIDTH's `SubcubicTree V`: two rooted full binary trees `left`, `right` whose leaves are
  the qubits, joined at their roots by the edge `e₀`. The inner vertices of the tree are the `node`s of `left` and
  `right` (every inner vertex has degree 3); the open edges are the edges at the leaves; the inner edges are `e₀` when
  both roots are `node`s, and the edge from each `node` below a root to its parent.
* **A tree tensor network on `T`** (`TTN`, VDVB07 pp. 5–6): a tensor `B : Fin d_l → Fin d_r → Fin d → ℂ` at every inner
  vertex (`Net.node`), with one index per incident edge: the edges to its two children and the edge to its parent (for
  the roots, `e₀`). The index of an open edge is the physical index of that qubit, of dimension `2` (`Net.leaf`); the
  index of an inner edge is a bond, contracted between the two tensors it joins. Contracting the tensors below a vertex
  gives a family of vectors on the qubits below it (`Net.vec`): `|i⟩_a` for a leaf `a`, and
  `Σ_{i,j} B i j k · φ_l(i) φ_r(j)` for a vertex with children `l`, `r`. The network **describes** `|ψ⟩` when
  `ψ = Σ_k φ_left(k) · φ_right(k)`, the contraction over `e₀` (`TTN.Describes`).
* **The dimension of the network** (`TTN.dim`, p. 6: "the maximal dimension of any tensor in the network") is the
  largest range of any index of any tensor, physical indices included.
* **Normal form** (`TTN.NormalForm`, p. 6, Eq. (18)): for every inner edge `e`, grouping the network across `e` writes
  `|ψ⟩ = Σ_i |φ^i_{A^e_T}⟩|ξ^i_{B^e_T}⟩` with both families, up to normalization, the Schmidt vectors of `|ψ⟩` across
  `(A^e_T, B^e_T)`: each family is orthogonal with nonzero members (`Orth`, `SchmidtForm`). Across the edge above a
  vertex, the `φ^i` are the vectors of the network below it; across `e₀`, the two families are those of `left` and
  `right`. (With the `φ^i` orthogonal and nonzero, the `ξ^i` with `ψ = Σ_i φ^i ξ^i` are unique, so asking for some such
  orthogonal `ξ^i` is asking that the network's own grouping be orthogonal.)
* **Bond dimensions** (`TTN.Bonds`): the range of the index on each inner edge `e` is the Schmidt rank `χ_{A^e_T,B^e_T}`
  of `|ψ⟩` (item ENTWIDTH's `cutRank`); `maxInner T ψ` is the largest Schmidt rank over the inner edges (`0` if there is
  none).
-/

namespace QCertBench.BOUNDEDSIM

open QCertBench.ENTWIDTH QCertBench.VREG

noncomputable section

variable {V : Type}

/-- Whether a rooted full binary tree is a `node` (an inner vertex) rather than a leaf. -/
def isInner : BTree V → Bool
  | .leaf _ => false
  | .node _ _ => true

/-! ## Vectors on subsets of the qubits -/

/-- A function of the full label depends only on the labels in `A`: a vector on the qubits of `A`. -/
def DependsOn (A : Set V) (f : VQubits V → ℂ) : Prop :=
  ∀ x y : VQubits V, (∀ a ∈ A, x a = y a) → f x = f y

/-- A family of vectors that is orthogonal (`Σ_x f_i(x)* f_j(x) = 0` for `i ≠ j`) with nonzero members. -/
def Orth [Fintype V] [DecidableEq V] {ι : Type} (f : ι → VQubits V → ℂ) : Prop :=
  (∀ i j, i ≠ j → ∑ x, star (f i x) * f j x = 0) ∧ ∀ i, f i ≠ 0

/-- **`|ψ⟩ = Σ_i |φ^i⟩|ξ^i⟩` across `(A, V ∖ A)`, with both families, up to normalization, Schmidt vectors**: the `φ^i`
are vectors on `A`, orthogonal and nonzero, and there are vectors `ξ^i` on `V ∖ A`, orthogonal and nonzero, with
`ψ = Σ_i φ^i ξ^i`. -/
def SchmidtForm [Fintype V] [DecidableEq V] (A : Finset V) (ψ : VState V) {k : ℕ} (φ : Fin k → VQubits V → ℂ) : Prop :=
  (∀ i, DependsOn (A : Set V) (φ i)) ∧ Orth φ ∧
    ∃ ξ : Fin k → VQubits V → ℂ, (∀ i, DependsOn (A : Set V)ᶜ (ξ i)) ∧ Orth ξ ∧ ∀ x, ψ x = ∑ i, φ i x * ξ i x

/-! ## Tree tensor networks -/

/-- **The tensors of a tree tensor network below a vertex** of a rooted full binary tree `t`, whose upper edge has an
index of range `d`: nothing at a leaf (its upper edge carries the physical index, of range `2`), and at an inner vertex
a tensor `B i j k` with one index for each of its two lower edges and one (`k`) for its upper edge. -/
inductive Net : BTree V → ℕ → Type
  | leaf (a : V) : Net (.leaf a) 2
  | node {l r : BTree V} {dl dr : ℕ} (d : ℕ) (nl : Net l dl) (nr : Net r dr) (B : Fin dl → Fin dr → Fin d → ℂ) :
      Net (.node l r) d

namespace Net

/-- **The vectors of the network below a vertex**, one for each value of the index on its upper edge: `|i⟩_a` for a
leaf `a`, and `φ(k) = Σ_{i,j} B i j k · φ_l(i) φ_r(j)` for an inner vertex (contracting its lower indices). -/
def vec : {t : BTree V} → {d : ℕ} → Net t d → Fin d → VQubits V → ℂ
  | _, _, .leaf a, i, x => if x a = i then 1 else 0
  | _, _, .node _ nl nr B, k, x => ∑ i, ∑ j, B i j k * nl.vec i x * nr.vec j x

/-- The largest range of an index of a tensor below the vertex (`0` below a leaf, where there is no tensor). -/
def dim : {t : BTree V} → {d : ℕ} → Net t d → ℕ
  | _, _, .leaf _ => 0
  | _, _, @Net.node _ _ _ dl dr d nl nr _ => max (max (max dl dr) d) (max nl.dim nr.dim)

variable [Fintype V] [DecidableEq V]

/-- **Normal form below the vertex**: across the edge above every inner vertex strictly below it, `|ψ⟩` is in
`SchmidtForm` with the vectors of the network below that vertex. -/
def NormalBelow (ψ : VState V) : {t : BTree V} → {d : ℕ} → Net t d → Prop
  | _, _, .leaf _ => True
  | _, _, @Net.node _ l r _ _ _ nl nr _ =>
      (isInner l = true → SchmidtForm l.leaves.toFinset ψ nl.vec) ∧
        (isInner r = true → SchmidtForm r.leaves.toFinset ψ nr.vec) ∧ nl.NormalBelow ψ ∧ nr.NormalBelow ψ

/-- **Bond dimensions below the vertex**: the index on the edge above every inner vertex strictly below it has range
the Schmidt rank of `|ψ⟩` across that edge. -/
def BondsBelow (ψ : VState V) : {t : BTree V} → {d : ℕ} → Net t d → Prop
  | _, _, .leaf _ => True
  | _, _, @Net.node _ l r dl dr _ nl nr _ =>
      (isInner l = true → dl = cutRank l.leaves.toFinset ψ) ∧ (isInner r = true → dr = cutRank r.leaves.toFinset ψ) ∧
        nl.BondsBelow ψ ∧ nr.BondsBelow ψ

end Net

/-- **A tree tensor network on the subcubic tree `T`** (VDVB07 pp. 5–6): the tensors on the two sides of `e₀`, whose
index on `e₀` has range `d`. -/
structure TTN (T : SubcubicTree V) where
  d : ℕ
  left : Net T.left d
  right : Net T.right d

namespace TTN

variable {T : SubcubicTree V}

/-- **The vector the network describes**: the contraction over `e₀`, `Σ_k φ_left(k) · φ_right(k)`. -/
def state (N : TTN T) : VQubits V → ℂ :=
  fun x => ∑ k, N.left.vec k x * N.right.vec k x

/-- **The network is a description of `|ψ⟩`** (VDVB07 Eq. (15)): its contraction is `ψ`. -/
def Describes (N : TTN T) (ψ : VState V) : Prop :=
  ∀ x, ψ x = N.state x

/-- **The dimension of the network** (VDVB07 p. 6): the largest range of an index of any of its tensors. -/
def dim (N : TTN T) : ℕ :=
  max N.left.dim N.right.dim

variable [Fintype V] [DecidableEq V]

/-- **Normal form** (VDVB07 p. 6): across every inner edge, the grouped network is a Schmidt decomposition of `|ψ⟩` up to
normalization; across `e₀` (when both roots are inner vertices) the two families are the vectors of `left` and
`right`. -/
def NormalForm (N : TTN T) (ψ : VState V) : Prop :=
  N.left.NormalBelow ψ ∧ N.right.NormalBelow ψ ∧
    (isInner T.left = true → isInner T.right = true → Orth N.left.vec ∧ Orth N.right.vec)

/-- **Bond dimensions**: the index on every inner edge has range the Schmidt rank of `|ψ⟩` across that edge. -/
def Bonds (N : TTN T) (ψ : VState V) : Prop :=
  N.left.BondsBelow ψ ∧ N.right.BondsBelow ψ ∧
    (isInner T.left = true → isInner T.right = true → N.d = cutRank T.left.leaves.toFinset ψ)

end TTN

/-- **The inner edge cuts of `T`**: `A^e_T` for every inner edge `e` (an edge between two inner vertices): `e₀` when
both roots are inner vertices, and the edge above each inner vertex below a root. -/
def innerCuts [DecidableEq V] (T : SubcubicTree V) : Finset (Finset V) :=
  (if isInner T.left = true ∧ isInner T.right = true then {T.left.leaves.toFinset} else ∅) ∪
    (((T.left.lower ++ T.right.lower).filter fun s => isInner s).map fun s => s.leaves.toFinset).toFinset

/-- **`max_{e inner} χ_{A^e_T,B^e_T}(|ψ⟩)`**, the largest Schmidt rank of `|ψ⟩` across an inner edge of `T` (`0` if `T`
has no inner edge). -/
def maxInner [Fintype V] [DecidableEq V] (T : SubcubicTree V) (ψ : VState V) : ℕ :=
  (innerCuts T).sup fun A => cutRank A ψ

end

end QCertBench.BOUNDEDSIM
