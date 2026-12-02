import QCertBench.PATCOMPOSE.Model

/-!
# PATCOMPOSE: composing patterns (statement)

Item `PATCOMPOSE` (`items/PATCOMPOSE/ITEM.md`), library block `patcompose`. The definitions are in
`QCertBench.PATCOMPOSE.Model` (composition, tensor product, renaming), on items `PATTERN`'s patterns
and `PATTERNSEM`'s semantics. This file states; it proves nothing. `QCertBench.PATCOMPOSE.Main`
proves `statement : Statement`.

## What is stated

The block: "(D) Patterns `𝒫₁`, `𝒫₂` are composable if `V₁ ∩ V₂ = O₁ = I₂`; the composite `𝒫₂𝒫₁`
… (Definition 2). If `V₁ ∩ V₂ = ∅`, the tensor product `𝒫₁ ⊗ 𝒫₂` … (Definition 3). Renaming qubits
along an injection … (T) Compositionality for composition (Theorem 1, as its proof shows): `𝒫₂𝒫₁`
realizes `⟦𝒫₂⟧ ∘ ⟦𝒫₁⟧`."

* The definitions (D) are `Composable`, `compose`, `Tensorable`, `tensor` and `rename` in
  `Model.lean`.
* `Branches` (Theorem 1's proof, DKP07 p. 12: the branch diagrams of `𝒫₁` and `𝒫₂` "can be pasted
  together … It follows that the pasted diagram describes the same branches as does the one
  associated to the composite `𝒫₂𝒫₁`"): for valid composable patterns, the branches of `𝒫₂𝒫₁` are
  exactly the pairs of a branch of `𝒫₁` and one of `𝒫₂`, and each branch map of `𝒫₂𝒫₁` is the
  branch map of `𝒫₂` after that of `𝒫₁`.
* `Compositionality` (Theorem 1, the composition case, as its proof shows: "the composite pattern
  `𝒫₂𝒫₁` realizes `T₂T₁`"): the map realized by `𝒫₂𝒫₁` is the map realized by `𝒫₂` after the map
  realized by `𝒫₁`, and it is a channel.

Not claimed (rule 5, issue MC-3): the tensor case of Theorem 1 (its proof says only "A similar
argument applies to the case of a tensor combination"), the preservation of the definiteness
conditions under composition and tensor product (p. 8: "It is routine to verify"), and that renaming
"can always make them composable" (p. 8, asserted without proof). Theorem 1 as printed,
`⟦𝒫₁𝒫₂⟧ = ⟦𝒫₂⟧⟦𝒫₁⟧`, has the composite's factors in the other order (MC-3); the claim is what the
proof shows.
-/

namespace QCertBench.PATCOMPOSE

open Matrix QCertBench.PATTERN QCertBench.PATTERNSEM QCertBench.CPTP

universe u c

/-- **The branches of a composite** (DKP07 Theorem 1's proof, p. 12: the diagrams of the branches of
`𝒫₁` and `𝒫₂` "can be pasted together, since `O₁ = I₂`, and `𝔥_{O₁} = 𝔥_{I₂}`. But then, it is
enough to notice 1) that preparation steps `p₂` in `𝒫₂` commute with all actions in `𝒫₁` since they
apply on disjoint sets of qubits, and 2) that no action taken in `𝒫₂` depends on the measurements
outcomes in `𝒫₁`. It follows that the pasted diagram describes the same branches as does the one
associated to the composite `𝒫₂𝒫₁`"). For valid composable patterns (item `PATTERN`'s `Valid`):
every pair of branches `s₁` of `𝒫₁` and `s₂` of `𝒫₂` is split from exactly one branch of `𝒫₂𝒫₁`,
every branch of `𝒫₂𝒫₁` splits as exactly one such pair, and the branch map of `𝒫₂𝒫₁` on `s` is
`A_{s₂} A_{s₁}`, with the registers of `O₁` and `I₂` identified. -/
def Branches : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (P₁ P₂ : Pattern Q), P₁.Valid → P₂.Valid → Composable P₁ P₂ →
    (∀ (s₁ : Outcomes P₁) (s₂ : Outcomes P₂), ∃! s : Outcomes (compose P₂ P₁),
      SplitsAs P₁ P₂ s s₁ s₂) ∧
    (∀ s : Outcomes (compose P₂ P₁), ∃! p : Outcomes P₁ × Outcomes P₂,
      SplitsAs P₁ P₂ s p.1 p.2) ∧
    ∀ (s : Outcomes (compose P₂ P₁)) (s₁ : Outcomes P₁) (s₂ : Outcomes P₂),
      SplitsAs P₁ P₂ s s₁ s₂ →
        branchMap (compose P₂ P₁) s = branchMap P₂ s₂ ∘ₗ castReg P₁.O P₂.I ∘ₗ branchMap P₁ s₁

/-- **Theorem 1, the composition case** (DKP07 p. 12: "For two patterns `𝒫₁` and `𝒫₂` we have
`⟦𝒫₁𝒫₂⟧ = ⟦𝒫₂⟧⟦𝒫₁⟧`"; the proof: "suppose further that `𝒫₁` and `𝒫₂` respectively realize some
cptp-maps `T₁` and `T₂`. We need to show that the composite pattern `𝒫₂𝒫₁` realizes `T₂T₁`"). For
valid composable patterns, the map realized by `𝒫₂𝒫₁` (item `PATTERNSEM`'s `realize`) is `T₂ ∘ T₁`,
with `T₁`'s output read on the register of `I₂` (`castOp`), and it is a channel (item `CPTP`'s
`IsChannel`, complete positivity tested on ancilla types in the universe `c`). -/
def Compositionality : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (P₁ P₂ : Pattern Q), P₁.Valid → P₂.Valid → Composable P₁ P₂ →
    (∀ ρ, realize (compose P₂ P₁) ρ = realize P₂ (castOp P₁.O P₂.I (realize P₁ ρ))) ∧
    IsChannel.{c} (realize (compose P₂ P₁))

/-- The statement of item `PATCOMPOSE`, for qubit names in the universe `u` and complete positivity
tested in the universe `c`. -/
def Statement : Prop :=
  Branches.{u} ∧ Compositionality.{u, c}

end QCertBench.PATCOMPOSE
