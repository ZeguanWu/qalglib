import QCertBench.LEARNGRAPH.Statement

/-!
# LEARNGRAPH: basic facts on learning graphs

Proof module: nonnegativity of the complexities, the flow into `∅`, and the bounds between a flow,
the complexity for an input and the positive complexity.
-/

namespace QCertBench.LEARNGRAPH

open Finset

noncomputable section

namespace LearningGraph

variable {n : ℕ} {α : Type*} (G : LearningGraph n)

/-- The inputs of `D` with a given value are finitely many. -/
lemma finite_inputs {β : Type*} (D : Finset β) (f : β → Fin 2) (b : Fin 2) :
    Finite {y // y ∈ D ∧ f y = b} :=
  Finite.of_injective (fun y => (⟨y.1, y.2.1⟩ : {y // y ∈ D}))
    (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))

lemma head_ne_empty (e : Finset (Fin n) × Fin n) : head e ≠ ∅ :=
  Finset.insert_ne_empty _ _

lemma negComplexity_nonneg : 0 ≤ G.negComplexity :=
  Finset.sum_nonneg fun e he => (G.weight_pos e he).le

lemma flowCost_nonneg (p : Finset (Fin n) × Fin n → ℝ) : 0 ≤ G.flowCost p :=
  Finset.sum_nonneg fun e he => div_nonneg (sq_nonneg _) (G.weight_pos e he).le

/-- No arc ends at `∅`. -/
lemma inflow_empty (p : Finset (Fin n) × Fin n → ℝ) : G.inflow p ∅ = 0 := by
  unfold inflow
  apply Finset.sum_eq_zero
  intro e he
  exact absurd (Finset.mem_filter.1 he).2 (head_ne_empty e)

variable {G}

lemma posComplexityAt_nonneg (f : (Fin n → α) → Fin 2) (D : Finset (Fin n → α))
    (x : Fin n → α) : 0 ≤ G.posComplexityAt f D x :=
  Real.sInf_nonneg fun _ ⟨p, _, hc⟩ => hc ▸ G.flowCost_nonneg p

lemma posComplexity_nonneg (f : (Fin n → α) → Fin 2) (D : Finset (Fin n → α)) :
    0 ≤ G.posComplexity f D :=
  Real.iSup_nonneg fun _ => posComplexityAt_nonneg f D _

lemma posComplexityAt_le {f : (Fin n → α) → Fin 2} {D : Finset (Fin n → α)} {x : Fin n → α}
    {p : Finset (Fin n) × Fin n → ℝ} (hp : G.IsFlow f D x p) :
    G.posComplexityAt f D x ≤ G.flowCost p :=
  csInf_le ⟨0, fun _ ⟨q, _, hc⟩ => hc ▸ G.flowCost_nonneg q⟩ ⟨p, hp, rfl⟩

/-- Any lower bound for every flow of `x` bounds the complexity for `x`. -/
lemma le_posComplexityAt {f : (Fin n → α) → Fin 2} {D : Finset (Fin n → α)} {x : Fin n → α}
    (hx : ∃ p, G.IsFlow f D x p) {r : ℝ} (h : ∀ p, G.IsFlow f D x p → r ≤ G.flowCost p) :
    r ≤ G.posComplexityAt f D x := by
  obtain ⟨p, hp⟩ := hx
  exact le_csInf ⟨_, p, hp, rfl⟩ fun _ ⟨q, hq, hc⟩ => hc ▸ h q hq

lemma posComplexityAt_le_posComplexity {f : (Fin n → α) → Fin 2} {D : Finset (Fin n → α)}
    {x : Fin n → α} (hx : x ∈ D) (hfx : f x = 1) :
    G.posComplexityAt f D x ≤ G.posComplexity f D := by
  unfold posComplexity
  have : Finite {y // y ∈ D ∧ f y = 1} := finite_inputs D f 1
  exact le_ciSup (f := fun y : {y // y ∈ D ∧ f y = 1} => G.posComplexityAt f D y.1)
    (Set.finite_range _).bddAbove ⟨x, hx, hfx⟩

end LearningGraph

end

end QCertBench.LEARNGRAPH
