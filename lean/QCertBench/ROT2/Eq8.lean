import QCertBench.ROT2.Rotation

/-!
# ROT2: BHMT Eq. (8)

Eq. (8) is the block form in BHMT's coordinates. For `0 < a < 1` and `θ` as in Eq. (5),
`sin θ = √a` and `cos θ = √(1 − a)` (both are nonnegative on `[0, π/2]`). With the unit vectors
`g = Ψ₁/√a ∈ K` and `b = Ψ₀/√(1 − a) ∈ Kᗮ`, `Ψ = sin θ g + cos θ b`, and `rotation_pow` gives
`Q^j Ψ = sin((2j+1)θ) g + cos((2j+1)θ) b`, which is Eq. (8).
-/

namespace QCertBench.ROT2

open scoped InnerProductSpace

variable (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **BHMT Eq. (8).** -/
theorem eq8_proof : Eq8 𝕜 E := by
  intro K _ ψ hψ ha0 ha1 θ hθ hθ0 hθ1 j
  -- `sin θ = √a`, `cos θ = √(1 − a)`
  have hs0 : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hc0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
  have hs : Real.sin θ = Real.sqrt (succProb K ψ) := by
    rw [← hθ, Real.sqrt_sq hs0]
  have hc : Real.cos θ = Real.sqrt (1 - succProb K ψ) := by
    rw [← Real.sqrt_sq hc0]
    congr 1
    linarith [Real.sin_sq_add_cos_sq θ]
  have hsa : 0 < Real.sqrt (succProb K ψ) := Real.sqrt_pos.mpr ha0
  have hca : 0 < Real.sqrt (1 - succProb K ψ) := Real.sqrt_pos.mpr (by linarith)
  -- `‖Ψ₁‖ = √a`, `‖Ψ₀‖ = √(1 − a)`
  have hgn : ‖good K ψ‖ = Real.sqrt (succProb K ψ) := by
    rw [succProb, Real.sqrt_sq (norm_nonneg _)]
  have hbn : ‖bad K ψ‖ = Real.sqrt (1 - succProb K ψ) := by
    have h := norm_sq_eq K ψ
    rw [hψ, one_pow] at h
    rw [show 1 - succProb K ψ = ‖bad K ψ‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  -- The unit vectors `g = Ψ₁/√a` and `b = Ψ₀/√(1 − a)`.
  obtain ⟨g, hg⟩ : ∃ g : E, g = (((Real.sqrt (succProb K ψ))⁻¹ : ℝ) : 𝕜) • good K ψ :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : E, b = (((Real.sqrt (1 - succProb K ψ))⁻¹ : ℝ) : 𝕜) • bad K ψ :=
    ⟨_, rfl⟩
  have hgK : g ∈ K := hg ▸ K.smul_mem _ (good_mem K ψ)
  have hbK : b ∈ Kᗮ := hb ▸ Kᗮ.smul_mem _ (bad_mem K ψ)
  have hg1 : ‖g‖ = 1 := by
    rw [hg, norm_smul, RCLike.norm_ofReal, hgn, abs_of_pos (inv_pos.mpr hsa),
      inv_mul_cancel₀ hsa.ne']
  have hb1 : ‖b‖ = 1 := by
    rw [hb, norm_smul, RCLike.norm_ofReal, hbn, abs_of_pos (inv_pos.mpr hca),
      inv_mul_cancel₀ hca.ne']
  have hψeq : ψ = (Real.sin θ : 𝕜) • g + (Real.cos θ : 𝕜) • b := by
    rw [hg, hb, hs, hc, smul_smul, smul_smul, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul,
      mul_inv_cancel₀ hsa.ne', mul_inv_cancel₀ hca.ne', RCLike.ofReal_one, one_smul, one_smul,
      good_add_bad]
  have hrot := rotation_pow K θ hgK hbK hg1 hb1 j
  rw [← hψeq] at hrot
  rw [hrot, hg, hb, smul_smul, smul_smul, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul,
    div_eq_mul_inv, div_eq_mul_inv]

end QCertBench.ROT2
