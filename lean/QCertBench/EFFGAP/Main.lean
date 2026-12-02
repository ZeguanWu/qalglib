import QCertBench.EFFGAP.Core

/-!
# EFFGAP: main theorem

`statement` is the theorem of item `EFFGAP`: the frozen `Statement` (`Statement.lean`, SHA-256 in
`items/EFFGAP/FROZEN.sha256`). The proof is `LMRSS11`'s (`Core.lean`, `lmr_bound`), and the other two
forms are the same lemma: `Eigen.lean` gives a complete orthonormal set of eigenvectors
(`exists_phaseEigenbasis`), shows that the block's `P_Θ` is `LMRSS11`'s sum over it
(`smallPhaseProj_eq_lmrProj`), and that `Mon18`'s `P_χ` is `P_{2χ}` (`mon18Proj_eq`).
-/

namespace QCertBench.EFFGAP

open QCertBench.JORDANROT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The block's form, for later items: `‖P_Θ Π_B w‖ ≤ (Θ/2)‖w‖`. -/
theorem smallPhase_bound {A B : E →L[ℂ] E} (hA : IsStarProjection A) (hB : IsStarProjection B)
    {Θ : ℝ} (hΘ : 0 ≤ Θ) {w : E} (hw : A w = 0) :
    ‖smallPhaseProj (reflProd B A) Θ (B w)‖ ≤ Θ / 2 * ‖w‖ := by
  obtain ⟨b, θ, hb⟩ := exists_phaseEigenbasis (reflProd B A) (reflProd_inner hA hB)
  rw [smallPhaseProj_eq_lmrProj (reflProd_inner hA hB) hb]
  exact lmr_bound hA hB hb hΘ hw

theorem statement (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : Statement E := by
  intro A B hA hB Θ hΘ w hw
  refine ⟨smallPhase_bound hA hB hΘ hw, fun n b θ hb => lmr_bound hA hB hb hΘ hw, ?_⟩
  rw [mon18Proj_eq]
  have h := smallPhase_bound hA hB (mul_nonneg zero_le_two hΘ) hw
  rwa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h

end QCertBench.EFFGAP
