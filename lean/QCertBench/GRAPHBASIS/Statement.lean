import QCertBench.GRAPHBASIS.Model

/-!
# GRAPHBASIS: the graph-state basis (statement)

Item `GRAPHBASIS` (`items/GRAPHBASIS/ITEM.md`), library block `graphbasis`. The definitions are
in `QCertBench.GRAPHBASIS.Model` (and GRAPHSTATE's and VREG's `Model.lean`), whose headers record
the model. This file states; it proves nothing. `QCertBench.GRAPHBASIS.Main` proves
`statement : Statement`.

## What is stated

The block: (T) for `W ⊆ V` let `|W⟩_G = σ_z^W |G⟩`. Then `K_a |W⟩_G = (-1)^{[a∈W]} |W⟩_G` for
every `a ∈ V`, and the `2^{|V|}` vectors `|W⟩_G` form an orthonormal basis of `𝓗_V` (HDERVB06
Proposition 3; proof p. 16: `σ_z^b` commutes with `K_a` for `a ≠ b` and anticommutes with `K_b`,
and vectors with different eigenvalue tuples are orthogonal). Hence each joint eigenspace of the
`K_a` is one-dimensional, and `|G⟩⟨G| = 2^{-|V|} ∑_{σ∈𝒮} σ` (Eq. (30)).

* `ZCommutation`: the step of the proof, `σ_z^b K_a = K_a σ_z^b` for `a ≠ b`,
  `σ_z^b K_b = -K_b σ_z^b`, and so `K_a σ_z^W = (-1)^{W_a} σ_z^W K_a` (used in Eq. (31)).
* `Eigenvalues`: Eqs. (28), (29), (31); distinct `W ≠ W'` have eigenvalue tuples that differ in at
  least one position.
* `GraphStateBasis`: Proposition 3 itself: vectors with different eigenvalue tuples are orthogonal,
  `⟨W|W'⟩ = δ_{WW'}`, and the `2^{|V|}` vectors `|W⟩_G` are an orthonormal basis of `𝓗_V`.
* `JointEigenspaces`: "each joint eigenspace of the `K_a` is one-dimensional": the joint
  eigenspace for the eigenvalues `(-1)^{W_a}` is the line through `|W⟩_G` (as an intersection of
  Mathlib eigenspaces, with dimension `1`; as "every joint eigenvector is a multiple"; for unit
  vectors, up to a global phase), and every other tuple of eigenvalues has no joint eigenvector.
* `StabilizerProjector`: Eqs. (30) and (32), with `𝒮` GRAPHSTATE's `graphStabilizer G e` in
  PAULI's `U(2ⁿ)` along any bijection `e : V ≃ Fin n`: `𝒮` is finite, Eq. (32) on CIRCUIT's
  register, and Eq. (30) both on CIRCUIT's register and on the vertex register (the sum over `𝒮`
  transported back along `e`).
-/

namespace QCertBench.GRAPHBASIS

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.DENSITY
open scoped InnerProductSpace

noncomputable section

universe u

/-- **The step of the proof of HDERVB06 Proposition 3** (p. 16: "`σ_z^b` commutes with all
correlation operators `K_a` for `a ≠ b` and anti-commutes with `K_b`"), and its consequence for
`σ_z^W = ∏_{b∈W} σ_z^b` used in Eq. (31): `K_a σ_z^W = (-1)^{W_a} σ_z^W K_a`. -/
def ZCommutation : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ a b : V, a ≠ b → onSite b pauliZMat * corrOp G a = corrOp G a * onSite b pauliZMat) ∧
    (∀ b : V, onSite b pauliZMat * corrOp G b = -(corrOp G b * onSite b pauliZMat)) ∧
    ∀ (W : Finset V) (a : V),
      corrOp G a * onSet W pauliZMat = wSign W a • (onSet W pauliZMat * corrOp G a)

/-- **HDERVB06 Eqs. (28), (29), (31)** (Proposition 3, p. 16). `|∅⟩_G = |G⟩`;
`K_a |W⟩_G = (-1)^{W_a} |W⟩_G` for every `W ⊆ V` and every `a ∈ V`; and two distinct sets
`W ≠ W'` "correspond to eigenvectors … with eigenvalues that differ in at least one position
`a ∈ V`". -/
def Eigenvalues : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    graphBasis G ∅ = graphState G ∧
    (∀ (W : Finset V) (a : V), vact (corrOp G a) (graphBasis G W) = wSign W a • graphBasis G W) ∧
    ∀ W W' : Finset V, W ≠ W' → ∃ a : V, wSign W a ≠ wSign W' a

/-- **HDERVB06 Proposition 3** ("Graph state basis", p. 16): the states `|W⟩_G = σ_z^W |G⟩` form a
basis of `(ℂ²)^V`. With the proof's steps: common eigenvectors of the `K_a` whose eigenvalue
tuples differ are orthogonal; `⟨W|W'⟩ = δ_{WW'}`; and "since there are `2^N` possible sets, the
eigenvectors `{|W⟩}_{W⊆V}` form a basis": an orthonormal basis of `𝓗_V` indexed by the `2^{|V|}`
subsets of `V`. -/
def GraphStateBasis : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ (φ ψ : VState V) (s t : V → ℂ), (∀ a : V, vact (corrOp G a) φ = s a • φ) →
      (∀ a : V, vact (corrOp G a) ψ = t a • ψ) → s ≠ t → ⟪φ, ψ⟫_ℂ = 0) ∧
    (∀ W W' : Finset V, ⟪graphBasis G W, graphBasis G W'⟫_ℂ = if W = W' then 1 else 0) ∧
    Orthonormal ℂ (graphBasis G) ∧
    (∃ b : OrthonormalBasis (Finset V) ℂ (VState V), ⇑b = graphBasis G) ∧
    Fintype.card (Finset V) = 2 ^ Fintype.card V

/-- **"Hence each joint eigenspace of the `K_a` is one-dimensional"** (the block; HDERVB06 p. 15:
"the set of eigenstates to all possible eigenvalues for `K_a` is a basis"). For every `W ⊆ V`:
the joint eigenspace `⋂_a ker(K_a - (-1)^{W_a})` (Mathlib's `Module.End.eigenspace`) is the line
`ℂ |W⟩_G` and has dimension `1`; every vector `φ` with `K_a φ = (-1)^{W_a} φ` for all `a` is a
multiple of `|W⟩_G`, and a unit vector is `|W⟩_G` up to a global phase. Every non-zero common
eigenvector of the `K_a`, with any eigenvalues `s_a`, is a multiple of some `|W⟩_G`, and then
`s_a = (-1)^{W_a}`. -/
def JointEigenspaces : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ W : Finset V,
      (⨅ a : V, Module.End.eigenspace (vact (corrOp G a) : VState V →ₗ[ℂ] VState V) (wSign W a)) =
        Submodule.span ℂ {graphBasis G W}) ∧
    (∀ W : Finset V,
      Module.finrank ℂ
        (⨅ a : V, Module.End.eigenspace (vact (corrOp G a) : VState V →ₗ[ℂ] VState V)
          (wSign W a) : Submodule ℂ (VState V)) = 1) ∧
    (∀ (W : Finset V) (φ : VState V), (∀ a : V, vact (corrOp G a) φ = wSign W a • φ) →
      ∃ c : ℂ, φ = c • graphBasis G W) ∧
    (∀ (W : Finset V) (φ : VState V), ‖φ‖ = 1 → (∀ a : V, vact (corrOp G a) φ = wSign W a • φ) →
      VEqUpToPhase φ (graphBasis G W)) ∧
    ∀ (s : V → ℂ) (φ : VState V), φ ≠ 0 → (∀ a : V, vact (corrOp G a) φ = s a • φ) →
      ∃ W : Finset V, s = wSign W ∧ ∃ c : ℂ, φ = c • graphBasis G W

/-- **HDERVB06 Eqs. (30) and (32)** (p. 16): "The projector onto the graph state has a direct
representation in terms of the corresponding stabilizer `𝒮`: `|G⟩⟨G| = 2^{-N} ∑_{σ∈𝒮} σ`", and
"a similar calculation verifies eq. (30): `⟨W| ∑_{σ∈𝒮} σ |W'⟩ = 2^N δ_{W∅} δ_{W'∅}`". `𝒮` is
GRAPHSTATE's `graphStabilizer G e`, the group generated by the `K_a` in PAULI's `U(2ⁿ)` on CIRCUIT's
register along a bijection `e : V ≃ Fin n` (vertex `a` on wire `e a`); it is finite, and the sum
over it is Mathlib's `finsum` over its elements. Eq. (32) is stated for the basis vectors carried to
CIRCUIT's register (`relabel e`); Eq. (30) on CIRCUIT's register, and on the vertex register with
each `σ ∈ 𝒮` carried back along `e` (`relabelOp e.symm`). `|ψ⟩⟨ψ|` is DENSITY's `ketbra`. -/
def StabilizerProjector : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)
    (e : V ≃ Fin n),
    (graphStabilizer G e : Set (UOp n)).Finite ∧
    (∀ W W' : Finset V,
      ⟪relabel e (graphBasis G W),
        act (∑ᶠ σ ∈ (graphStabilizer G e : Set (UOp n)), (σ : Op n)) (relabel e (graphBasis G W'))⟫_ℂ =
          (2 : ℂ) ^ Fintype.card V * (if W = ∅ then 1 else 0) * (if W' = ∅ then 1 else 0)) ∧
    ketbra (relabel e (graphState G)) =
      ((2 : ℂ) ^ Fintype.card V)⁻¹ • ∑ᶠ σ ∈ (graphStabilizer G e : Set (UOp n)), (σ : Op n) ∧
    ketbra (graphState G) =
      ((2 : ℂ) ^ Fintype.card V)⁻¹ •
        ∑ᶠ σ ∈ (graphStabilizer G e : Set (UOp n)), relabelOp e.symm (σ : Op n)

/-- The statement of item `GRAPHBASIS`. -/
def Statement : Prop :=
  ZCommutation.{u} ∧ Eigenvalues.{u} ∧ GraphStateBasis.{u} ∧ JointEigenspaces.{u} ∧
    StabilizerProjector.{u}

end

end QCertBench.GRAPHBASIS
