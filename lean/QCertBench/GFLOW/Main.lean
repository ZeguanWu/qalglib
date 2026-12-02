import QCertBench.GFLOW.Runnable

/-!
# GFLOW: the main theorem

`statement : Statement`: BKMP07's Theorem 2 in the `(Y, Z)` case, with MP08's (G2′), for every such
gflow, every product order and every angles.
-/

namespace QCertBench.GFLOW

open QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.PATTERNSEM QCertBench.CPTP
  Matrix

/-- A phase has `conj c · c = 1`. -/
lemma star_mul_self_of_norm {c : ℂ} (hc : ‖c‖ = 1) : star c * c = 1 := by
  rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]
  norm_num

/-- **The claim `GFlowRunnable`.** -/
theorem gflowRunnable : GFlowRunnable.{u} := fun _ _ _ og _ _ _ _ _ α hg hyz hord =>
  gflowRunnable_of og α hg hyz hord

/-- **The claim `GFlowBranchMaps`.** -/
theorem gflowBranchMaps : GFlowBranchMaps.{u} := fun _ _ _ og _ _ _ _ _ α hg hyz hord s =>
  branchMap_gflowPattern og α hg hyz hord s

/-- Branch maps that are phases of `U_G` are phases of one another. -/
theorem upToPhase_gflowPattern {V : Type*} [Fintype V] [DecidableEq V] (og : OpenGraph V)
    [DecidableRel og.G.Adj] {lam : PlaneAssignment V} {g : V → Finset V} {gt : V → V → Prop}
    {ord : List V} (α : V → ℝ) (hg : IsGFlow og lam g gt) (hyz : AllYZ og lam)
    (hord : FLOW.IsMeasOrder og gt ord) :
    StronglyDeterministicUpToPhase (gflowPattern og lam g ord α) := by
  intro s s'
  obtain ⟨c, hc, h⟩ := branchMap_gflowPattern og α hg hyz hord s
  obtain ⟨c', hc', h'⟩ := branchMap_gflowPattern og α hg hyz hord s'
  refine ⟨c * star c', ?_, LinearMap.ext fun ψ => ?_⟩
  · rw [norm_mul, norm_star, hc, hc', one_mul]
  · rw [h ψ, LinearMap.smul_apply, h' ψ]
    change c • gflowMap og lam α ψ = (c * star c') • (c' • gflowMap og lam α ψ)
    rw [smul_smul, mul_assoc, star_mul_self_of_norm hc', mul_one]

/-- **The claim `GFlowDeterministic`.** -/
theorem gflowDeterministic : GFlowDeterministic.{u} := by
  intro V _ _ og _ lam g gt ord α hg hyz hord
  refine ⟨fun β => ?_, fun β => ?_⟩
  · rw [withAngles_gflowPattern]
    exact upToPhase_gflowPattern og β hg hyz hord
  · rw [withAngles_gflowPattern]
    exact deterministic_of_upToPhase _ (gflowRunnable_of og β hg hyz hord).2
      (upToPhase_gflowPattern og β hg hyz hord)

/-- **The claim `GFlowEmbedding`** (BKMP07 Theorem 2 with FLOW-1's embedding). -/
theorem gflowEmbedding : GFlowEmbedding.{u} := by
  intro V _ _ og _ lam g gt ord α hg hyz hord
  have hV := (gflowRunnable_of og α hg hyz hord).2
  have hcard : ((gflowPattern og lam g ord α).V \ (gflowPattern og lam g ord α).O).card =
      og.Oᶜ.card := by
    simp [gflowPattern, OpenGraph.toPattern, Finset.compl_eq_univ_sdiff]
  have hr : (Real.sqrt 2 ^ og.Oᶜ.card) ^ 2 =
      (Fintype.card (Outcomes (gflowPattern og lam g ord α)) : ℝ) := by
    rw [card_outcomes, hcard, sqrt_two_pow_sq]
  obtain ⟨hiso, hreal⟩ := isometry_of_phases (branchMat (gflowPattern og lam g ord α))
    (gflowMat og lam α) (branchMat_gflowPattern og α hg hyz hord) (sum_branchMat _ hV) hr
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
  exact (hreal ρ).trans ((aux _ (gflowMat og lam α) ρ).trans
    (congrArg (· • (gflowMat og lam α * ρ * (gflowMat og lam α)ᴴ)) hc))

/-- **The item's statement.** -/
theorem statement : Statement.{u} :=
  ⟨gflowRunnable, gflowBranchMaps, gflowDeterministic, gflowEmbedding⟩

end QCertBench.GFLOW
