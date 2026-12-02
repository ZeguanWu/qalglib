import QCertBench.UNIVRESOURCE.Model

/-!
# UNIVRESOURCE: the statement (VDMB07 Theorem 1 and Corollary 2, and the bridge to item LOCC)

Item `UNIVRESOURCE` (`items/UNIVRESOURCE/ITEM.md`), library block `univresource`. The definitions are in
`QCertBench.UNIVRESOURCE.Model` (with VREG's registers and item LOCC's bipartite model).

* `Theorem1` (VDMB07 Theorem 1, p. 20): for a universal resource `Ψ` and a type II monotone `E`, `E(Ψ) = E*`.
* `Corollary2` (VDMB07 Corollary 2, p. 20): if some type II monotone has `E(Ψ) < E*`, then `Ψ` is not a universal
  resource.
* `Bridge`: grouping the sites into `S` and `V ∖ S` turns a deterministic LOCC transformation among single-qubit
  parties into one of item LOCC's bipartite model (LOCC's `Protocol` is the two-party coarse-graining of this
  item's `Protocol`).

Not claimed (scope option B, `ITEM.md`): VDMB07 Corollary 1 (`E(Ψ_2D) = E*` for the 2D cluster states), whose step
"the universality of the 2D cluster states" is cited (RB01, RBB03) and is in the library only in Scheme-1 semantics
(item CLUSTERLAYOUT); Definition 2 (efficient universal resources), deferred to item LATTICEUNIV (no model of
classical side processing).
-/

namespace QCertBench.UNIVRESOURCE

open QCertBench.CIRCUIT QCertBench.VREG

/-- **VDMB07 Theorem 1** (p. 20): let `Ψ` be a universal resource (a family of states on at least one qubit each) and
`E` a type II entanglement monotone; then `E(Ψ) = E*`. -/
def Theorem1 : Prop :=
  ∀ (ι : Type) (Ψ : ι → Σ N : ℕ, State N) (E : ∀ n : ℕ, State n → ℝ),
    (∀ i, 1 ≤ (Ψ i).1 ∧ ‖(Ψ i).2‖ = 1) → IsUniversal Ψ → IsTypeII E → supOn E Ψ = supAll E

/-- **VDMB07 Corollary 2** (p. 20): let `Ψ` be a resource (a family of states on at least one qubit each), and suppose
that there is a type II monotone `E` with `E(Ψ) < E*`; then `Ψ` is not a universal resource. -/
def Corollary2 : Prop :=
  ∀ (ι : Type) (Ψ : ι → Σ N : ℕ, State N) (E : ∀ n : ℕ, State n → ℝ),
    (∀ i, 1 ≤ (Ψ i).1 ∧ ‖(Ψ i).2‖ = 1) → IsTypeII E → supOn E Ψ < supAll E → ¬ IsUniversal Ψ

/-- **The bridge to item LOCC**: for every finite set of sites `V` and every `S ⊆ V`, if `|ψ⟩` can be transformed into
`|φ⟩` by deterministic LOCC with the sites as parties, then, with the sites of `S` as Alice's system and the others as
Bob's, `|ψ⟩` can be transformed into `|φ⟩` in item LOCC's bipartite model. -/
def Bridge : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (S : Finset V) (ψ φ : VState V),
    LOCCTransforms ψ φ → LOCC.LOCCTransforms (bisplit S ψ) (bisplit S φ)

/-- **The statement of item `UNIVRESOURCE`.** -/
def Statement : Prop :=
  Theorem1 ∧ Corollary2 ∧ Bridge

end QCertBench.UNIVRESOURCE
