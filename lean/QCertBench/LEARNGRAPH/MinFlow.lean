import QCertBench.LEARNGRAPH.Basic

/-!
# LEARNGRAPH: the minimum over flows exists (`Bel12` §3.1)

Proof module. "The complexity for input `x` is the minimum complexity over all possible flows."
A flow can be set to `0` off the arcs without changing anything (`restrict`). On the functions that
vanish off the arcs, the flows of complexity at most that of a given flow form a closed and bounded,
hence compact, set (`|p_e| ≤ √(w_e c)`), and the flow complexity is continuous, so it has a minimum
there; that minimum is the least complexity of all flows. `flowMinAttained_claim`.
-/

namespace QCertBench.LEARNGRAPH

open Finset

noncomputable section

namespace LearningGraph

variable {n : ℕ} {α : Type*} (G : LearningGraph n)

/-- The flow set to `0` off the arcs. -/
def restrict (p : Finset (Fin n) × Fin n → ℝ) : Finset (Fin n) × Fin n → ℝ :=
  fun e => if e ∈ G.arcs then p e else 0

lemma sum_restrict (p : Finset (Fin n) × Fin n → ℝ) (s : Finset (Finset (Fin n) × Fin n))
    (hs : s ⊆ G.arcs) : ∑ e ∈ s, G.restrict p e = ∑ e ∈ s, p e :=
  Finset.sum_congr rfl fun e he => by simp [restrict, hs he]

lemma inflow_restrict (p : Finset (Fin n) × Fin n → ℝ) (S : Finset (Fin n)) :
    G.inflow (G.restrict p) S = G.inflow p S :=
  G.sum_restrict p _ (Finset.filter_subset _ _)

lemma outflow_restrict (p : Finset (Fin n) × Fin n → ℝ) (S : Finset (Fin n)) :
    G.outflow (G.restrict p) S = G.outflow p S :=
  G.sum_restrict p _ (Finset.filter_subset _ _)

lemma flowCost_restrict (p : Finset (Fin n) × Fin n → ℝ) :
    G.flowCost (G.restrict p) = G.flowCost p :=
  Finset.sum_congr rfl fun e he => by simp [restrict, he]

lemma isFlow_restrict {f : (Fin n → α) → Fin 2} {D : Finset (Fin n → α)} {x : Fin n → α}
    {p : Finset (Fin n) × Fin n → ℝ} (hp : G.IsFlow f D x p) : G.IsFlow f D x (G.restrict p) :=
  ⟨by rw [outflow_restrict]; exact hp.1, fun S hS hna => by
    rw [inflow_restrict, outflow_restrict]; exact hp.2 S hS hna⟩

lemma continuous_inflow (S : Finset (Fin n)) : Continuous fun p => G.inflow p S :=
  continuous_finsetSum _ fun e _ => continuous_apply e

lemma continuous_outflow (S : Finset (Fin n)) : Continuous fun p => G.outflow p S :=
  continuous_finsetSum _ fun e _ => continuous_apply e

lemma continuous_flowCost : Continuous fun p => G.flowCost p :=
  continuous_finsetSum _ fun e _ => ((continuous_apply e).pow 2).div_const _

lemma isClosed_flows (f : (Fin n → α) → Fin 2) (D : Finset (Fin n → α)) (x : Fin n → α) :
    IsClosed {p | G.IsFlow f D x p} := by
  have : {p | G.IsFlow f D x p} = {p | G.outflow p ∅ = 1} ∩
      ⋂ S : Finset (Fin n), {p | S ≠ ∅ → ¬ Accepting f D S x → G.inflow p S = G.outflow p S} := by
    ext p
    simp [IsFlow]
  rw [this]
  refine (isClosed_eq (G.continuous_outflow ∅) continuous_const).inter (isClosed_iInter fun S => ?_)
  by_cases h : S ≠ ∅ ∧ ¬ Accepting f D S x
  · have : {p | S ≠ ∅ → ¬ Accepting f D S x → G.inflow p S = G.outflow p S} =
        {p | G.inflow p S = G.outflow p S} := by
      ext p
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun hp => hp h.1 h.2, fun hp _ _ => hp⟩
    rw [this]
    exact isClosed_eq (G.continuous_inflow S) (G.continuous_outflow S)
  · have : {p | S ≠ ∅ → ¬ Accepting f D S x → G.inflow p S = G.outflow p S} = Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro h1 h2
      exact absurd ⟨h1, h2⟩ h
    rw [this]
    exact isClosed_univ

/-- A function that vanishes off the arcs is bounded by its flow complexity. -/
lemma abs_le_of_flowCost_le {p : Finset (Fin n) × Fin n → ℝ} (hp : ∀ e ∉ G.arcs, p e = 0) {c : ℝ}
    (hc : G.flowCost p ≤ c) (e : Finset (Fin n) × Fin n) :
    |p e| ≤ ∑ e' ∈ G.arcs, Real.sqrt (G.weight e' * c) := by
  by_cases he : e ∈ G.arcs
  · have hw := G.weight_pos e he
    have h1 : p e ^ 2 / G.weight e ≤ G.flowCost p :=
      Finset.single_le_sum (f := fun e => p e ^ 2 / G.weight e)
        (fun e' he' => div_nonneg (sq_nonneg _) (G.weight_pos e' he').le) he
    have h2 : p e ^ 2 ≤ G.weight e * c := by
      rw [div_le_iff₀ hw] at h1
      nlinarith
    exact (Real.abs_le_sqrt h2).trans
      (Finset.single_le_sum (f := fun e' => Real.sqrt (G.weight e' * c))
        (fun _ _ => Real.sqrt_nonneg _) he)
  · rw [hp e he, abs_zero]
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

end LearningGraph

open LearningGraph in
/-- **`Bel12` §3.1**: the minimum over flows is attained. -/
theorem flowMinAttained_claim : FlowMinAttained := by
  intro n α G f D x ⟨p₀, hp₀⟩
  set c := G.flowCost p₀
  set R := ∑ e' ∈ G.arcs, Real.sqrt (G.weight e' * c)
  let K : Set (Finset (Fin n) × Fin n → ℝ) :=
    {p | G.IsFlow f D x p} ∩ {p | G.flowCost p ≤ c} ∩ ⋂ e ∈ (G.arcs : Set _)ᶜ, {p | p e = 0}
  have hKc : IsClosed K := by
    refine ((G.isClosed_flows f D x).inter (isClosed_le G.continuous_flowCost continuous_const)).inter
      (isClosed_biInter fun e _ => isClosed_eq (continuous_apply e) continuous_const)
  have hKsub : K ⊆ Metric.closedBall 0 R := by
    rintro p ⟨⟨_, hcost⟩, hzero⟩
    have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hz : ∀ e ∉ G.arcs, p e = 0 := by
      intro e he
      exact Set.mem_iInter₂.1 hzero e he
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    intro e
    rw [Real.norm_eq_abs]
    exact G.abs_le_of_flowCost_le hz hcost e
  have hKcomp : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded hKc (Metric.isBounded_closedBall.subset hKsub)
  have hrK : G.restrict p₀ ∈ K := by
    refine ⟨⟨G.isFlow_restrict hp₀, show G.flowCost (G.restrict p₀) ≤ c by rw [G.flowCost_restrict]⟩, ?_⟩
    refine Set.mem_iInter₂.2 fun e he => ?_
    show G.restrict p₀ e = 0
    simp only [LearningGraph.restrict]
    exact ite_eq_right (by simpa using he)
  obtain ⟨q, hqK, hmin⟩ :=
    hKcomp.exists_isMinOn ⟨_, hrK⟩ G.continuous_flowCost.continuousOn
  have hleast : IsLeast {r | ∃ p, G.IsFlow f D x p ∧ r = G.flowCost p} (G.flowCost q) := by
    refine ⟨⟨q, hqK.1.1, rfl⟩, ?_⟩
    rintro r ⟨p, hp, rfl⟩
    by_cases hpc : G.flowCost p ≤ c
    · have hrp : G.restrict p ∈ K := by
        refine ⟨⟨G.isFlow_restrict hp, show G.flowCost (G.restrict p) ≤ c by
          rw [G.flowCost_restrict]; exact hpc⟩, ?_⟩
        refine Set.mem_iInter₂.2 fun e he => ?_
        show G.restrict p e = 0
        simp only [LearningGraph.restrict]
        exact ite_eq_right (by simpa using he)
      have := hmin hrp
      simp only [Set.mem_ofPred_eq] at this
      rwa [G.flowCost_restrict] at this
    · exact hqK.1.2.trans (not_le.1 hpc).le
  exact ⟨q, hqK.1.1, (hleast.csInf_eq).symm⟩

end

end QCertBench.LEARNGRAPH
