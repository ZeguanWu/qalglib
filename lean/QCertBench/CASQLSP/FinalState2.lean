import QCertBench.CASQLSP.FinalState

/-!
# CASQLSP: the state after `T` walk steps (the theorem)
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.DISCADIAB
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma av_sum {κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    av (∑ i ∈ s, f i) v = ∑ i ∈ s, av (f i) v := by
  simp only [av, map_sum, ContinuousLinearMap.sum_apply]

/-- **The `±i` decomposition**: if `W²ψ = −ψ` then `ψ = E_iψ + E_{−i}ψ`. -/
lemma decomp_pm (W : Matrix ι ι ℂ) [IsStarNormal W] (ψ : EuclideanSpace ℂ ι)
    (h : av (W * W) ψ = -ψ) :
    ψ = av (eproj W Complex.I) ψ + av (eproj W (-Complex.I)) ψ := by
  have hg : ∀ μ, μ ≠ Complex.I → μ ≠ -Complex.I → av (eproj W μ) ψ = 0 := by
    intro μ h1 h2
    have e1 : eproj W μ * (W * W) = (μ * μ) • eproj W μ := by
      rw [← mul_assoc, eproj_mul', smul_mul_assoc, eproj_mul', smul_smul]
    have e2 : (μ * μ) • av (eproj W μ) ψ = -av (eproj W μ) ψ := by
      rw [← av_smul, ← e1, av_mul, h, map_neg]
    have hμ : μ * μ + 1 ≠ 0 := by
      intro h0
      have h3 : (μ - Complex.I) * (μ + Complex.I) = 0 := by
        have : (μ - Complex.I) * (μ + Complex.I) = μ * μ - Complex.I ^ 2 := by ring
        rw [this, Complex.I_sq]; linear_combination h0
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact h1 (sub_eq_zero.1 h4)
      · exact h2 (eq_neg_of_add_eq_zero_left h4)
    have : (μ * μ + 1) • av (eproj W μ) ψ = 0 := by rw [add_smul, one_smul, e2, neg_add_cancel]
    exact (smul_eq_zero.1 this).resolve_left hμ
  have hI : Complex.I ≠ -Complex.I := by
    intro h0
    have : (2 : ℂ) * Complex.I = 0 := by linear_combination h0
    simp at this
  have hsum : ψ = ∑ μ ∈ spec W, av (eproj W μ) ψ := by
    conv_lhs => rw [← av_one ψ, ← sum_eproj W]
    rw [av_sum]
  conv_lhs => rw [hsum]
  have hs1 : ∑ μ ∈ spec W, av (eproj W μ) ψ =
      ∑ μ ∈ spec W ∪ {Complex.I, -Complex.I}, av (eproj W μ) ψ := by
    refine Finset.sum_subset Finset.subset_union_left fun μ _ hμ => ?_
    rw [eproj_of_notMem W (fun h => hμ (mem_spec.2 h))]
    simp [av]
  have hs2 : ∑ μ ∈ ({Complex.I, -Complex.I} : Finset ℂ), av (eproj W μ) ψ =
      ∑ μ ∈ spec W ∪ {Complex.I, -Complex.I}, av (eproj W μ) ψ := by
    refine Finset.sum_subset Finset.subset_union_right fun μ _ hμ => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hμ
    exact hg μ hμ.1 hμ.2
  rw [hs1, ← hs2, Finset.sum_pair hI]

end

end QCertBench.CASQLSP
