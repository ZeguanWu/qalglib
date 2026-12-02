import QCertBench.GFLOW.Model

/-!
# GFLOW: generalized flow and the determinism theorem (statement)

Item `GFLOW` (`items/GFLOW/ITEM.md`), library block `gflow`. The definitions are in
`QCertBench.GFLOW.Model`; its header quotes the sources (BKMP07, arXiv:quant-ph/0702212v1; MP08,
arXiv:0709.2670v1) and lists the model.

## What is claimed (reading choice R1)

BKMP07 Theorem 2 (p. 8) in the case its proof covers (p. 9: "We prove one case, where all the
measurements are assumed to be in `(Y, Z)` plane"): for a generalized flow `(g, >)` with MP08's
strict-future condition (G2′) (issue FLOW-2), every non-output measured in the `(Y, Z)` plane, every
product order `ord` along `>` (item FLOW's `IsMeasOrder`) and all angles `α⃗`:
* `GFlowRunnable`: the pattern is runnable (item PATTERN's `Runnable`) and valid (PATTERN's `Valid`,
  the patterns whose run item PATTERNSEM defines);
* `GFlowBranchMaps`: every branch map is `U_G` up to a global phase, the phase depending on the
  branch only;
* `GFlowDeterministic`: the pattern is uniformly and strongly deterministic up to a global phase (BKMP07
  p. 5; item PATTERNSEM's `Uniformly StronglyDeterministicUpToPhase`), and uniformly deterministic;
* `GFlowEmbedding`: it realizes `ρ ↦ 2^{|O^c|} U_G ρ U_G†`, and `2^{|O^c|/2} U_G` is an isometry: the
  unitary embedding (issue FLOW-1: the printed `U_G` is the common branch map up to phases, the
  embedding is `2^{|O^c|/2} U_G`).

**Not claimed** (R1): the `(X, Y)` and `(X, Z)` planes ("all other cases have a similar proof"; the
printed `Z` correction acts on `i` itself there, FLOW-2); stepwise determinism (asserted in the last
line of the proof, not argued); Theorem 3 and Lemma 4 (FLOW-3); "Trivially, any open graph state with a
flow also has a generalised flow" (p. 11, asserted). Exact strong determinism is not claimed: it fails
in the `(Y, Z)` plane (`ITEM.md`, issue GFLOW-1).
-/

namespace QCertBench.GFLOW

open QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.PATTERNSEM QCertBench.FLOW
  Matrix

/-- **BKMP07 Theorem 2, runnability** (the `(Y, Z)` case): for a gflow `(g, >)` with every non-output
in the `(Y, Z)` plane, a product order `ord` along `>` and any angles, the pattern `𝔓_{g,G}` is
runnable ((R0)–(R2)) and valid. -/
def GFlowRunnable.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (og : OpenGraph V) [DecidableRel og.G.Adj]
    (lam : PlaneAssignment V) (g : V → Finset V) (gt : V → V → Prop) (ord : List V) (α : V → ℝ),
    IsGFlow og lam g gt → AllYZ og lam → IsMeasOrder og gt ord →
      (gflowPattern og lam g ord α).Runnable ∧ (gflowPattern og lam g ord α).Valid

/-- **BKMP07 Theorem 2, the branch maps** (the `(Y, Z)` case; p. 9: `𝔓_{g,G} = (∏_{i∈O^c}
⟨+_{(Y,Z),α_i}|_i) E_G N_{I^c}`): every branch map of `𝔓_{g,G}` is `U_G` times a phase `c` with
`|c| = 1` that depends only on the branch. -/
def GFlowBranchMaps.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (og : OpenGraph V) [DecidableRel og.G.Adj]
    (lam : PlaneAssignment V) (g : V → Finset V) (gt : V → V → Prop) (ord : List V) (α : V → ℝ),
    IsGFlow og lam g gt → AllYZ og lam → IsMeasOrder og gt ord →
      ∀ s : Outcomes (gflowPattern og lam g ord α), ∃ c : ℂ, ‖c‖ = 1 ∧
        ∀ ψ : VState {a // a ∈ og.I},
          branchMap (gflowPattern og lam g ord α) s ψ = c • gflowMap og lam α ψ

/-- **BKMP07 Theorem 2, determinism** (the `(Y, Z)` case): `𝔓_{g,G}` is uniformly and strongly
deterministic up to a global phase, and uniformly deterministic (for every assignment of its
measurement angles). -/
def GFlowDeterministic.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (og : OpenGraph V) [DecidableRel og.G.Adj]
    (lam : PlaneAssignment V) (g : V → Finset V) (gt : V → V → Prop) (ord : List V) (α : V → ℝ),
    IsGFlow og lam g gt → AllYZ og lam → IsMeasOrder og gt ord →
      Uniformly StronglyDeterministicUpToPhase (gflowPattern og lam g ord α) ∧
        Uniformly Deterministic (gflowPattern og lam g ord α)

/-- **BKMP07 Theorem 2, the realized map** (the `(Y, Z)` case): `𝔓_{g,G}` realizes
`ρ ↦ 2^{|O^c|} U_G ρ U_G†`, and `2^{|O^c|/2} U_G` is an isometry (a unitary embedding). -/
def GFlowEmbedding.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (og : OpenGraph V) [DecidableRel og.G.Adj]
    (lam : PlaneAssignment V) (g : V → Finset V) (gt : V → V → Prop) (ord : List V) (α : V → ℝ),
    IsGFlow og lam g gt → AllYZ og lam → IsMeasOrder og gt ord →
      (∀ ρ : Matrix (VQubits {a // a ∈ og.I}) (VQubits {a // a ∈ og.I}) ℂ,
        realize (gflowPattern og lam g ord α) ρ =
          ((2 : ℂ) ^ og.Oᶜ.card) • (gflowMat og lam α * ρ * (gflowMat og lam α)ᴴ)) ∧
      (((Real.sqrt 2 ^ og.Oᶜ.card : ℝ) : ℂ) • gflowMat og lam α)ᴴ *
          (((Real.sqrt 2 ^ og.Oᶜ.card : ℝ) : ℂ) • gflowMat og lam α) = 1

/-- The item's statement. -/
def Statement.{u} : Prop :=
  GFlowRunnable.{u} ∧ GFlowBranchMaps.{u} ∧ GFlowDeterministic.{u} ∧ GFlowEmbedding.{u}

end QCertBench.GFLOW
