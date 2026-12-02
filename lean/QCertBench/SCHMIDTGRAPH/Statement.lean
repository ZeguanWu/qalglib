import QCertBench.SCHMIDTGRAPH.Defs

/-!
# SCHMIDTGRAPH: the statement

Item `SCHMIDTGRAPH` (`items/SCHMIDTGRAPH/ITEM.md`), block `schmidtgraph`. The definitions are in
`QCertBench.SCHMIDTGRAPH.Defs`; both files are frozen.

## The source claims

HEB04 (arXiv:quant-ph/0307130v7), Proposition 3, p. 7: "The partial trace with respect to any partition
`A` is `tr_A[|G⟩⟨G|] = (1/2^{|A|}) Σ_{z∈𝔽₂^A} U(z)|G − A⟩⟨G − A|U(z)†` (41) … `U(z) = ∏_{a∈A}
(∏_{b∈N_a} σ_z^{(b)})^{z_a}` (42). Therefore, the Schmidt measure of a graph state vector `|G⟩` with
respect to an arbitrary bipartition `(A, B)` is given by the rank of the submatrix `Γ_AB` of the adjacency
matrix `Γ_G`, `E_S(|G⟩) ≥ E_S^{(A,B)}(|G⟩) = log₂(rank(tr_A[|G⟩⟨G|])) = rank_{𝔽₂}(Γ_AB) =
½ rank_{𝔽₂}(Γ_{G_AB})` (43)". The proof (p. 13) restates `U(z)` as Eq. (80).

HDERVB06 (arXiv:quant-ph/0602096v1), Proposition 8, p. 46: "`ρ^A_G := tr_B(|G⟩⟨G|)` is given by
`ρ^A_G = (1/2^{|A|}) Σ_{σ∈𝒮_A} σ` (112), where `𝒮_A := {σ ∈ 𝒮 | supp(σ) ⊆ A}` (113) … `ρ^A_G` is up to some
factor a projection, i.e., `(ρ^A_G)² = (|𝒮_A|/2^{|A|}) ρ^A_G` (114). It projects onto the subspace in `𝐇^A`
spanned by the vectors `|Γ′B′⟩_{G[A]} = σ_z^{Γ′B′}|G[A]⟩` (`B′ ⊆ B`) (115) … In this basis, `ρ^A_G` can be
written as `ρ^A_G = (1/2^{|B|}) Σ_{B′⊆B} |Γ′B′⟩_{G[A]}⟨Γ′B′|` (117)" (p. 47). Proposition 10, p. 51:
"`SR_A(G) = rank_{𝔽₂}(Γ′)` (132)", with `SR_A(ψ) := log₂[rank(ρ^A_ψ)]` (131); p. 52: "Alternatively, …
`SR_A(G) = |A| − rank(𝒮_A)` (133)", where the proof uses "the minimal number of generators for `𝒮_A` is
given by `log₂(|𝒮_A|)`".

## The claims

* `ReducedStateB`: HEB04 Eq. (41), with `U(z)` in the form (80) (`cutOp`).
* `StabilizerSum`: HDERVB06 Eq. (112), for `𝒮` on any wires `e : V ≃ Fin n` (`𝒮_A` finite).
* `ProjectorForm`: HDERVB06 Eq. (114).
* `BasisForm`: HDERVB06 Eq. (117), with `B′ ⊆ B` as binary vectors `y`.
* `RangeSpan`: HDERVB06 p. 46, Eq. (115): `ρ^A_G` projects onto (its range is) the span of the
  `|Γ′B′⟩_{G[A]}`.
* `FlatSpectrum`: the block's "all nonzero eigenvalues of `ρ^A_G` are equal": every eigenvalue is `0` or
  `|𝒮_A|/2^{|A|}` (from Eq. (114)).
* `SchmidtRank`: HEB04 Eq. (43) and HDERVB06 Eq. (132): `rank tr_A[|G⟩⟨G|] = rank ρ^A_G = 2^{rank_{𝔽₂} Γ_AB}`,
  and their `log₂` (`Nat.log 2`) is `rank_{𝔽₂} Γ_AB`.
* `StabilizerRank`: HDERVB06 Eq. (133), with `rank(𝒮_A)` read as `log₂|𝒮_A|` as its proof does:
  `|𝒮_A| · rank ρ^A_G = 2^{|A|}` and `log₂ rank ρ^A_G = |A| − log₂|𝒮_A|`.

Not claimed (each recorded in `ITEM.md`): `E_S(|G⟩) ≥ E_S^{(A,B)}(|G⟩)` in (43), which rests on the
Schmidt measure (HEB04 §II.C, Eqs. (15), (21)–(23); a scope exclusion); `= ½ rank_{𝔽₂}(Γ_{G_AB})` in (43),
printed without a proof (rule 5, issue SCHMIDTGRAPH-1); the entropy and purity statements (HEB04 p. 7;
HDERVB06 Eq. (161), p. 66), asserted without proof (rule 5, issue SCHMIDTGRAPH-2).
-/

namespace QCertBench.SCHMIDTGRAPH

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.DENSITY

noncomputable section

universe u

/-- **HEB04 Proposition 3, Eq. (41)**: `tr_A[|G⟩⟨G|] = 2^{−|A|} Σ_{z∈𝔽₂^A} U(z)|G − A⟩⟨G − A|U(z)†`. -/
def ReducedStateB : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V),
    rhoB G A = ((2 : ℂ) ^ A.card)⁻¹ •
      ∑ z : {a // a ∈ A} → ZMod 2, ketbra (vact (cutOp G A z) (graphState (inducedOut G A)))

/-- **HDERVB06 Proposition 8, Eq. (112)**: `ρ^A_G = 2^{−|A|} Σ_{σ∈𝒮_A} σ`, for the stabilizer on any wires
`e`; `𝒮_A` is finite. -/
def StabilizerSum : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (n : ℕ) (e : V ≃ Fin n),
    (stabA G A e).Finite ∧ rhoA G A = ((2 : ℂ) ^ A.card)⁻¹ • ∑ᶠ σ ∈ stabA G A e, σ

/-- **HDERVB06 Proposition 8, Eq. (114)**: `(ρ^A_G)² = (|𝒮_A|/2^{|A|}) ρ^A_G`. -/
def ProjectorForm : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (n : ℕ) (e : V ≃ Fin n),
    rhoA G A * rhoA G A = ((stabA G A e).ncard / (2 : ℂ) ^ A.card) • rhoA G A

/-- **HDERVB06 Proposition 8, Eq. (117)**: `ρ^A_G = 2^{−|B|} Σ_{B′⊆B} |Γ′B′⟩_{G[A]}⟨Γ′B′|`. -/
def BasisForm : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V),
    rhoA G A = ((2 : ℂ) ^ Fintype.card {b // b ∉ A})⁻¹ •
      ∑ y : {b // b ∉ A} → ZMod 2, ketbra (cutKet G A y)

/-- **HDERVB06 Proposition 8, Eq. (115)**: `ρ^A_G` projects onto the subspace of `𝐇^A` spanned by the
`|Γ′B′⟩_{G[A]}`: its range is their span. -/
def RangeSpan : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V),
    LinearMap.range (vact (rhoA G A) : VState {a // a ∈ A} →ₗ[ℂ] VState {a // a ∈ A}) =
      Submodule.span ℂ (Set.range (cutKet G A))

/-- **The flat spectrum** (block `schmidtgraph`: "all nonzero eigenvalues of `ρ^A_G` are equal"): every
eigenvalue of `ρ^A_G` is `0` or `|𝒮_A|/2^{|A|}`. -/
def FlatSpectrum : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (n : ℕ) (e : V ≃ Fin n) (μ : ℂ) (v : VState {a // a ∈ A}),
    v ≠ 0 → vact (rhoA G A) v = μ • v → μ = 0 ∨ μ = (stabA G A e).ncard / (2 : ℂ) ^ A.card

/-- **The Schmidt rank** (HEB04 Eq. (43); HDERVB06 Proposition 10, Eqs. (131)–(132)): the reduced states on
both sides have rank `2^{rank_{𝔽₂} Γ_AB}`, so `log₂ rank = rank_{𝔽₂} Γ_AB`. -/
def SchmidtRank : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V),
    (rhoB G A).rank = 2 ^ (cutMat G A).rank ∧ Nat.log 2 (rhoB G A).rank = (cutMat G A).rank ∧
      (rhoA G A).rank = 2 ^ (cutMat G A).rank ∧ Nat.log 2 (rhoA G A).rank = (cutMat G A).rank

/-- **HDERVB06 Proposition 10, Eq. (133)**, with `rank(𝒮_A) = log₂|𝒮_A|` as in its proof:
`|𝒮_A| · rank ρ^A_G = 2^{|A|}`, so `log₂ rank ρ^A_G = |A| − log₂|𝒮_A|`. -/
def StabilizerRank : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (n : ℕ) (e : V ≃ Fin n),
    (stabA G A e).ncard * (rhoA G A).rank = 2 ^ A.card ∧
      Nat.log 2 (rhoA G A).rank = A.card - Nat.log 2 (stabA G A e).ncard

/-- **The statement of item SCHMIDTGRAPH.** -/
def Statement : Prop :=
  ReducedStateB.{u} ∧ StabilizerSum.{u} ∧ ProjectorForm.{u} ∧ BasisForm.{u} ∧ RangeSpan.{u} ∧
    FlatSpectrum.{u} ∧ SchmidtRank.{u} ∧ StabilizerRank.{u}

end

end QCertBench.SCHMIDTGRAPH
