import QCertBench.FLOW.Runnable
import QCertBench.FLOW.Order

/-!
# FLOW: the main theorem

`statement : Statement`: DK06's flow theorem (Theorem 1 with Lemma 1) for every flow, every product
order and every angles, and the existence of a product order.
-/

namespace QCertBench.FLOW

open QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.PATTERNSEM QCertBench.CPTP
  Matrix

/-- The matrix of every branch map is that of `U_{G,I,O,α⃗}`. -/
theorem branchMat_flowPattern {V : Type*} [Fintype V] [DecidableEq V] (og : OpenGraph V)
    [DecidableRel og.G.Adj] {f : V → V} {gt : V → V → Prop} {ord : List V} (α : V → ℝ)
    (hflow : IsFlow og f gt) (hord : IsMeasOrder og gt ord)
    (s : Outcomes (flowPattern og f ord α)) :
    branchMat (flowPattern og f ord α) s = flowMat og α := by
  ext y x
  exact congrArg (fun v : VState {a // a ∈ og.O} => v y)
    (branchMap_flowPattern og α hflow hord s (vket x))

/-- **The claim `FlowRunnable`.** -/
theorem flowRunnable : FlowRunnable.{u} := fun _ _ _ og _ _ _ _ α hflow hord =>
  flowRunnable_of og α hflow hord

/-- **The claim `FlowBranchMaps`.** -/
theorem flowBranchMaps : FlowBranchMaps.{u} := fun _ _ _ og _ _ _ _ α hflow hord s ψ =>
  branchMap_flowPattern og α hflow hord s ψ

/-- **The claim `FlowDeterministic`.** -/
theorem flowDeterministic : FlowDeterministic.{u} := by
  intro V _ _ og _ f gt ord α hflow hord
  have hsd : ∀ β : V → ℝ, StronglyDeterministic (flowPattern og f ord β) := fun β s s' =>
    LinearMap.ext fun ψ => by
      rw [branchMap_flowPattern og β hflow hord s ψ, branchMap_flowPattern og β hflow hord s' ψ]
  refine ⟨fun β => ?_, fun β => ?_⟩
  · rw [withAngles_flowPattern]
    exact hsd β
  · rw [withAngles_flowPattern]
    exact deterministic_of_upToPhase _ (flowRunnable_of og β hflow hord).2 (hsd β).upToPhase

/-- **The claim `FlowEmbedding`** (DK06 Theorem 1 with Lemma 1). -/
theorem flowEmbedding : FlowEmbedding.{u} := by
  intro V _ _ og _ f gt ord α hflow hord
  have hV := (flowRunnable_of og α hflow hord).2
  let s₀ : Outcomes (flowPattern og f ord α) := fun _ => 0
  have hsd : ∀ s', ∃ c : ℂ, ‖c‖ = 1 ∧
      branchMap (flowPattern og f ord α) s' = c • branchMap (flowPattern og f ord α) s₀ :=
    fun s' => ⟨1, by simp, by
      rw [one_smul]
      exact LinearMap.ext fun ψ => by
        rw [branchMap_flowPattern og α hflow hord s' ψ, branchMap_flowPattern og α hflow hord s₀ ψ]⟩
  obtain ⟨hiso, hreal⟩ := embedding_of_phases _ hV s₀ hsd
  have hcard : ((flowPattern og f ord α).V \ (flowPattern og f ord α).O).card = og.Oᶜ.card := by
    simp [flowPattern, OpenGraph.toPattern, Finset.compl_eq_univ_sdiff]
  rw [branchMat_flowPattern og α hflow hord s₀, hcard] at hiso hreal
  refine ⟨fun ρ => ?_, hiso⟩
  have aux : ∀ {m n : Type u} [Fintype m] [Fintype n] (c : ℝ) (M : Matrix m n ℂ)
      (ρ : Matrix n n ℂ), ((c : ℂ) • M) * ρ * ((c : ℂ) • M)ᴴ = ((c * c : ℝ) : ℂ) • (M * ρ * Mᴴ) := by
    intro m n _ _ c M ρ
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
  have hc : ((Real.sqrt 2 ^ og.Oᶜ.card * Real.sqrt 2 ^ og.Oᶜ.card : ℝ) : ℂ) =
      (2 : ℂ) ^ og.Oᶜ.card := by
    rw [← sq, sqrt_two_pow_sq]
    push_cast
    ring
  exact (hreal ρ).trans ((aux _ (flowMat og α) ρ).trans
    (congrArg (· • (flowMat og α * ρ * (flowMat og α)ᴴ)) hc))

/-- **The item's statement.** -/
theorem statement : Statement.{u} :=
  ⟨orderExists, flowRunnable, flowBranchMaps, flowDeterministic, flowEmbedding⟩

end QCertBench.FLOW
