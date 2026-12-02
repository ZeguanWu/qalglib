import QCertBench.GRAPHBASIS.Model

/-!
# SCHMIDTGRAPH: reduced states and Schmidt rank of graph states across a cut (definitions)

Item `SCHMIDTGRAPH` (`items/SCHMIDTGRAPH/ITEM.md`), library block `schmidtgraph` (item 199) of the
GRAPHSTATE family. This file only defines; `QCertBench.SCHMIDTGRAPH.Statement` states the claims. Every
definition below is part of the frozen statement.

## Sources

* M. Hein, J. Eisert, H. J. Briegel, *Multiparty entanglement in graph states*,
  arXiv:quant-ph/0307130v7 (library source `HEB04`): §III.B, Eq. (39) and Proposition 3, Eqs. (41)–(43),
  pp. 6–7; its proof, §IV, Eqs. (75)–(84), p. 13.
* M. Hein, W. Dür, J. Eisert, R. Raussendorf, M. Van den Nest, H.-J. Briegel, *Entanglement in graph
  states and its applications*, arXiv:quant-ph/0602096v1 (library source `HDERVB06`): p. 10 (sets as
  binary vectors), §2.2, Eqs. (28)–(30), (33), p. 16; §6, Proposition 8, Eqs. (111)–(117) and its proof,
  pp. 46–47; §7, Proposition 10, Eqs. (131)–(133) and its proof, pp. 51–52.

## Model

The register, splits and partial traces are item VREG's; graph states and the stabilizer `𝒮` are item
GRAPHSTATE's; the graph-state basis `|W⟩_G = σ_z^W |G⟩` is item GRAPHBASIS's; `ketbra` is item DENSITY's
(all accepted). A cut is a set `A : Finset V`, with `B = V ∖ A` the complement; VREG's `splitEquiv A`
puts `A` on the left and `B` on the right.

* `rhoA G A = tr_B |G⟩⟨G|` (HDERVB06's `ρ^A_G`, Eq. (111)) and `rhoB G A = tr_A |G⟩⟨G|` (HEB04's
  `tr_A[|G⟩⟨G|]`, Eq. (41)), by VREG's `ptraceR` and `ptraceL` after the split.
* `inducedIn G A` is `G[A]` and `inducedOut G A` is `G − A = G[B]` (HDERVB06 p. 9; HEB04 p. 7), `G` on
  the subtypes (Mathlib's `comap`).
* `cutMat G A` is the cut matrix `Γ_AB` (HDERVB06's `Γ′`, Eq. (116)): the `|A| × |B|` submatrix of
  Mathlib's adjacency matrix over `𝔽₂ = ZMod 2`.
* Subsets `B′ ⊆ B` and `z ∈ 𝔽₂^A` are binary vectors (HDERVB06 p. 10); `vecSupp v` is the set where
  `v = 1`.
* `cutOp G A z` is HEB04's `U(z)` on `B`, in its form (80): `∏_{b∈B} (σ_z^b)^{⟨e^b|Γ z⟩}`.
* `cutKet G A y` is HDERVB06's `|Γ′B′⟩_{G[A]} = σ_z^{Γ′B′}|G[A]⟩` (Eq. (115)).
* `stabA G A e` is HDERVB06's `𝒮_A` (Eq. (113)): the elements of GRAPHSTATE's stabilizer `𝒮` (on the wires
  `e : V ≃ Fin n`, brought back to the vertex register) whose support lies in `A`, i.e. of the form
  `σ_A ⊗ 1_B`, each taken as the operator `σ_A` on `𝐇^A`.
-/

namespace QCertBench.SCHMIDTGRAPH

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.DENSITY

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## The two sides of the cut -/

/-- **`G[A]`**, the subgraph induced by `A` (HDERVB06 p. 9 and Eq. (115): `G[A] = G ∖ B`), on the
subtype `{a // a ∈ A}`. -/
def inducedIn (G : SimpleGraph V) (A : Finset V) : SimpleGraph {a // a ∈ A} :=
  G.comap Subtype.val

instance (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    DecidableRel (inducedIn G A).Adj := fun a a' =>
  inferInstanceAs (Decidable (G.Adj a.1 a'.1))

/-- **`G − A = G[B]`**, the graph on the complement (HEB04 Eq. (41)), on the subtype `{b // b ∉ A}`. -/
def inducedOut (G : SimpleGraph V) (A : Finset V) : SimpleGraph {b // b ∉ A} :=
  G.comap Subtype.val

instance (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    DecidableRel (inducedOut G A).Adj := fun b b' =>
  inferInstanceAs (Decidable (G.Adj b.1 b'.1))

/-- **The cut matrix `Γ_AB`** (HDERVB06 Eq. (116), `Γ′`; HEB04 Eq. (39)): the `|A| × |B|` submatrix of the
adjacency matrix over `𝔽₂` (Mathlib's `adjMatrix`), the edges between `A` and `B`. -/
def cutMat (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    Matrix {a // a ∈ A} {b // b ∉ A} (ZMod 2) :=
  (G.adjMatrix (ZMod 2)).submatrix Subtype.val Subtype.val

/-- The set where a binary vector is `1` (HDERVB06 p. 10: sets and binary vectors are identified). -/
def vecSupp {ι : Type*} [Fintype ι] (v : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter fun i => v i = 1

/-! ## The reduced states -/

/-- **`ρ^A_G = tr_B |G⟩⟨G|`** (HDERVB06 Eq. (111) and Proposition 8): VREG's partial trace over the right
summand `B` after the split `splitEquiv A`. -/
def rhoA (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : VOp {a // a ∈ A} :=
  ptraceR (relabelOp (splitEquiv A).symm (ketbra (graphState G)))

/-- **`tr_A[|G⟩⟨G|]`** (HEB04 Proposition 3, Eq. (41), which traces out `A`): VREG's partial trace over
the left summand `A`. -/
def rhoB (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : VOp {b // b ∉ A} :=
  ptraceL (relabelOp (splitEquiv A).symm (ketbra (graphState G)))

/-! ## The operators and vectors of the two forms -/

/-- **HEB04's `U(z)`** on `B` (Eqs. (42), (80)): `∏_{b∈B} (σ_z^b)^{⟨e^b|Γ_AB z⟩}`, i.e. `σ_z` on the set
where `zᵀ Γ_AB = 1`. -/
def cutOp (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (z : {a // a ∈ A} → ZMod 2) :
    VOp {b // b ∉ A} :=
  onSet (vecSupp (z ᵥ* cutMat G A)) pauliZMat

/-- **`|Γ′B′⟩_{G[A]} = σ_z^{Γ′B′} |G[A]⟩`** (HDERVB06 Eq. (115)), for `B′ ⊆ B` as the binary vector `y`:
GRAPHBASIS's basis vector of `G[A]` at the set where `Γ_AB y = 1`. -/
def cutKet (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (y : {b // b ∉ A} → ZMod 2) :
    VState {a // a ∈ A} :=
  graphBasis (inducedIn G A) (vecSupp (cutMat G A *ᵥ y))

/-! ## The stabilizer elements supported in `A` -/

/-- **`𝒮_A = {σ ∈ 𝒮 | supp(σ) ⊆ A}`** (HDERVB06 Eq. (113)), each element taken as an operator on `𝐇^A`:
the `σ_A` with `σ = σ_A ⊗ 1_B` for some `σ` in GRAPHSTATE's stabilizer `𝒮` (on the wires `e`, brought back
to the vertex register by `relabelOp e.symm`). -/
def stabA (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) {n : ℕ} (e : V ≃ Fin n) :
    Set (VOp {a // a ∈ A}) :=
  {σA | ∃ σ ∈ graphStabilizer G e,
    relabelOp (splitEquiv A).symm (relabelOp e.symm (σ : Op n)) = opTensor σA 1}

end

end QCertBench.SCHMIDTGRAPH
