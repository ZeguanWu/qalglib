import QCertBench.ROT2.Basic

/-!
# ROT2: BHMT Lemma 1

BHMT (arXiv:quant-ph/0005055v1) states Lemma 1 without proof. It is the direct computation from
Eq. (1), as in Lin Lin (arXiv:2201.08309v1) Eq. (2.19) and de Wolf (arXiv:1907.09415v6) §7.2:
`R_K Ψ₁ = −Ψ₁`, `R_K Ψ₀ = Ψ₀`, `⟨Ψ|Ψ₁⟩ = a`, `⟨Ψ|Ψ₀⟩ = 1 − a` (for a unit `Ψ`), and
`Q x = −R_K x + 2⟨Ψ|R_K x⟩Ψ` with `Ψ = Ψ₁ + Ψ₀`.
-/

namespace QCertBench.ROT2

open scoped InnerProductSpace

variable (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **BHMT Lemma 1.** -/
theorem lemma1_proof : Lemma1 𝕜 E := by
  intro K _ ψ hψ
  have hsum : good K ψ + bad K ψ = ψ := good_add_bad K ψ
  -- `⟨Ψ|Ψ₁⟩ = a`
  have hψg : ⟪ψ, good K ψ⟫_𝕜 = (succProb K ψ : 𝕜) := by
    have h : ⟪good K ψ + bad K ψ, good K ψ⟫_𝕜 = (succProb K ψ : 𝕜) := by
      rw [inner_add_left, inner_bad_good, add_zero, inner_self_eq_norm_sq_to_K, succProb,
        RCLike.ofReal_pow]
    rwa [hsum] at h
  -- `‖Ψ₀‖² = 1 − a` and `⟨Ψ|Ψ₀⟩ = 1 − a`, for a unit `Ψ`
  have hbad : ‖bad K ψ‖ ^ 2 = 1 - succProb K ψ := by
    have h := norm_sq_eq K ψ
    rw [hψ, one_pow] at h
    linarith
  have hψb : ⟪ψ, bad K ψ⟫_𝕜 = ((1 - succProb K ψ : ℝ) : 𝕜) := by
    have h : ⟪good K ψ + bad K ψ, bad K ψ⟫_𝕜 = ((1 - succProb K ψ : ℝ) : 𝕜) := by
      rw [inner_add_left, inner_good_bad, zero_add, inner_self_eq_norm_sq_to_K, ← hbad,
        RCLike.ofReal_pow]
    rwa [hsum] at h
  rw [iter_apply', iter_apply', reflSub_of_mem (good_mem K ψ),
    reflSub_of_mem_orthogonal (bad_mem K ψ), inner_neg_right, hψg, hψb]
  -- Only `Ψ = Ψ₁ + Ψ₀` is left to use.
  clear hψg hψb hbad
  generalize good K ψ = ψ₁ at hsum ⊢
  generalize bad K ψ = ψ₀ at hsum ⊢
  generalize succProb K ψ = a
  subst hsum
  constructor
  · push_cast
    module
  · push_cast
    module

end QCertBench.ROT2
