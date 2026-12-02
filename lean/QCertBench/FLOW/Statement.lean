import QCertBench.FLOW.Model

/-!
# FLOW: flow and the flow theorem (statement)

Item `FLOW` (`items/FLOW/ITEM.md`), library block `flow`. The definitions are in
`QCertBench.FLOW.Model`; its header quotes the source (DK06, arXiv:quant-ph/0506062v2) and lists the
model.

## What is claimed (reading choice R1)

* `OrderExists`: DK06 p. 3, "the product can always be ordered according to `>`": a strict partial
  order has a linear extension on the non-outputs.
* Theorem 1 (pp. 2–3), for a flow `(f, >)`, every product order `ord` along `>` (every linear extension
  of `>` on `O^c`) and all angles `α⃗`:
  * `FlowRunnable`: the pattern is runnable (DK06's (R0)–(R2), item PATTERN's `Runnable`) and valid
    (item PATTERN's `Valid`, the patterns whose run item PATTERNSEM defines);
  * `FlowBranchMaps`: every branch map is `U_{G,I,O,α⃗}`, exactly, whatever the product order;
  * `FlowDeterministic`: the pattern is uniformly and strongly deterministic (item PATTERNSEM's
    `Uniformly StronglyDeterministic`), and uniformly deterministic;
  * `FlowEmbedding`: it realizes `ρ ↦ 2^{|O^c|} UρU†`, and `2^{|O^c|/2}U` is an isometry: the
    unitary embedding of DK06 Lemma 1 (issue FLOW-1: the printed `U` is the common branch map, the
    embedding is `2^{|O^c|/2}U`).

**Not claimed** (R1): the block's "Then `f` is injective", which DK06 states only on p. 5 ("by (F2), a
flow `(f, >)` is one-to-one") with that one-phrase reason (issue FLOW-7).
-/

namespace QCertBench.FLOW

open QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.PATTERNSEM Matrix

/-- **DK06 p. 3**: "the product can always be ordered according to `>`": every strict partial order
on `V` has a product order on the non-outputs. -/
def OrderExists.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (og : OpenGraph V) (gt : V → V → Prop),
    IsStrictOrder V gt → ∃ ord : List V, IsMeasOrder og gt ord

/-- **DK06 Theorem 1, runnability**: for a flow `(f, >)`, a product order `ord` along `>` and any
angles, the pattern `𝔓_{f,G,>,α⃗}` is runnable ((R0)–(R2)) and valid. -/
def FlowRunnable.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (og : OpenGraph V) [DecidableRel og.G.Adj]
    (f : V → V) (gt : V → V → Prop) (ord : List V) (α : V → ℝ),
    IsFlow og f gt → IsMeasOrder og gt ord →
      (flowPattern og f ord α).Runnable ∧ (flowPattern og f ord α).Valid

/-- **DK06 Theorem 1, the branch maps** ("by the last equation, all branch maps are equal"): every
branch map of `𝔓_{f,G,>,α⃗}` is `U_{G,I,O,α⃗} = (∏_{i∈O^c} ⟨+_{α_i}|_i) E_G N^0_{I^c}`. -/
def FlowBranchMaps.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (og : OpenGraph V) [DecidableRel og.G.Adj]
    (f : V → V) (gt : V → V → Prop) (ord : List V) (α : V → ℝ),
    IsFlow og f gt → IsMeasOrder og gt ord →
      ∀ (s : Outcomes (flowPattern og f ord α)) (ψ : VState {a // a ∈ og.I}),
        branchMap (flowPattern og f ord α) s ψ = flowMap og α ψ

/-- **DK06 Theorem 1, determinism**: `𝔓_{f,G,>,α⃗}` is uniformly and strongly deterministic, and
uniformly deterministic (for every assignment of its measurement angles). -/
def FlowDeterministic.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (og : OpenGraph V) [DecidableRel og.G.Adj]
    (f : V → V) (gt : V → V → Prop) (ord : List V) (α : V → ℝ),
    IsFlow og f gt → IsMeasOrder og gt ord →
      Uniformly StronglyDeterministic (flowPattern og f ord α) ∧
        Uniformly Deterministic (flowPattern og f ord α)

/-- **DK06 Theorem 1, the realized map, with Lemma 1**: `𝔓_{f,G,>,α⃗}` realizes
`ρ ↦ 2^{|O^c|} UρU†`, and `2^{|O^c|/2} U` is an isometry (a unitary embedding). -/
def FlowEmbedding.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (og : OpenGraph V) [DecidableRel og.G.Adj]
    (f : V → V) (gt : V → V → Prop) (ord : List V) (α : V → ℝ),
    IsFlow og f gt → IsMeasOrder og gt ord →
      (∀ ρ : Matrix (VQubits {a // a ∈ og.I}) (VQubits {a // a ∈ og.I}) ℂ,
        realize (flowPattern og f ord α) ρ =
          ((2 : ℂ) ^ og.Oᶜ.card) • (flowMat og α * ρ * (flowMat og α)ᴴ)) ∧
      (((Real.sqrt 2 ^ og.Oᶜ.card : ℝ) : ℂ) • flowMat og α)ᴴ *
          (((Real.sqrt 2 ^ og.Oᶜ.card : ℝ) : ℂ) • flowMat og α) = 1

/-- The item's statement. -/
def Statement.{u} : Prop :=
  OrderExists.{u} ∧ FlowRunnable.{u} ∧ FlowBranchMaps.{u} ∧ FlowDeterministic.{u} ∧
    FlowEmbedding.{u}

end QCertBench.FLOW
