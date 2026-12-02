import QCertBench.DIAMOND.Model
import QCertBench.DIAMOND.TraceNorm

/-!
# DIAMOND: the induced trace norm

* `isGreatest_inducedTraceNorm`: the supremum of TQI Definition 3.37 is a maximum, by TQI's argument
  (p. 167): the unit ball is compact and `M ↦ ‖Φ(M)‖₁` is continuous;
* `traceNorm_apply_le`, `inducedTraceNorm_le`: `‖Φ(M)‖₁ ≤ ‖Φ‖₁ ‖M‖₁`, and the least such constant;
* `inducedTraceNorm_add_le`, `inducedTraceNorm_neg`, `inducedTraceNorm_comp_le`: the norm
  properties the route uses (TQI calls `‖·‖₁` a norm, (3.242)).
-/

namespace QCertBench.DIAMOND

open Matrix QCertBench.TRACEDIST QCertBench.HELSTROM

noncomputable section

variable {X Y W : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype W]
  [DecidableEq W]

/-- **The maximum of TQI Definition 3.37**: the supremum is attained on the unit ball. -/
theorem isGreatest_inducedTraceNorm (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) :
    IsGreatest ((fun M => traceNorm (Φ M)) '' {M | traceNorm M ≤ 1}) (inducedTraceNorm Φ) := by
  have hf : Continuous fun M : Matrix X X ℂ => traceNorm (Φ M) :=
    continuous_traceNorm.comp (LinearMap.continuous_of_finiteDimensional Φ)
  have h0 : (0 : Matrix X X ℂ) ∈ {M : Matrix X X ℂ | traceNorm M ≤ 1} := by
    simp [traceNorm_zero]
  obtain ⟨M₀, hM₀, hmax⟩ := isCompact_traceNorm_ball.exists_isMaxOn ⟨0, h0⟩ hf.continuousOn
  have hg : IsGreatest ((fun M => traceNorm (Φ M)) '' {M | traceNorm M ≤ 1})
      (traceNorm (Φ M₀)) :=
    ⟨⟨M₀, hM₀, rfl⟩, fun r ⟨M, hM, hr⟩ => hr ▸ isMaxOn_iff.1 hmax M hM⟩
  rw [inducedTraceNorm, hg.csSup_eq]
  exact hg

theorem le_inducedTraceNorm (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) {M : Matrix X X ℂ}
    (hM : traceNorm M ≤ 1) : traceNorm (Φ M) ≤ inducedTraceNorm Φ :=
  (isGreatest_inducedTraceNorm Φ).2 ⟨M, hM, rfl⟩

theorem inducedTraceNorm_nonneg (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) :
    0 ≤ inducedTraceNorm Φ :=
  (traceNorm_nonneg _).trans (le_inducedTraceNorm Φ (M := 0) (by simp [traceNorm_zero]))

/-- `‖Φ(M)‖₁ ≤ ‖Φ‖₁ ‖M‖₁`. -/
theorem traceNorm_apply_le (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) (M : Matrix X X ℂ) :
    traceNorm (Φ M) ≤ inducedTraceNorm Φ * traceNorm M := by
  by_cases hM : M = 0
  · subst hM
    simp [traceNorm_zero]
  · set t := traceNorm M with ht_def
    have ht : 0 < t := by
      refine lt_of_le_of_ne (traceNorm_nonneg M) (Ne.symm fun h => hM ?_)
      exact (FIDELITY.traceNorm_eq_zero_iff M).1 h
    have hnorm : ‖((t⁻¹ : ℝ) : ℂ)‖ = t⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    have h1 : traceNorm (((t⁻¹ : ℝ) : ℂ) • M) ≤ 1 := by
      rw [traceNorm_smul, hnorm, ← ht_def, inv_mul_cancel₀ ht.ne']
    have h2 := le_inducedTraceNorm Φ h1
    rw [map_smul, traceNorm_smul, hnorm] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 ht.le
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h3
    linarith

/-- If `‖Φ(M)‖₁ ≤ c ‖M‖₁` for all `M`, with `c ≥ 0`, then `‖Φ‖₁ ≤ c`. -/
theorem inducedTraceNorm_le {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ M, traceNorm (Φ M) ≤ c * traceNorm M) : inducedTraceNorm Φ ≤ c := by
  obtain ⟨⟨M, hM, hMeq⟩, -⟩ := isGreatest_inducedTraceNorm Φ
  rw [← hMeq]
  exact (h M).trans (mul_le_of_le_one_right hc hM)

theorem inducedTraceNorm_add_le (Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) :
    inducedTraceNorm (Φ + Ψ) ≤ inducedTraceNorm Φ + inducedTraceNorm Ψ := by
  refine inducedTraceNorm_le (add_nonneg (inducedTraceNorm_nonneg Φ) (inducedTraceNorm_nonneg Ψ))
    fun M => ?_
  calc traceNorm ((Φ + Ψ) M) = traceNorm (Φ M + Ψ M) := rfl
    _ ≤ traceNorm (Φ M) + traceNorm (Ψ M) := traceNorm_add_le _ _
    _ ≤ inducedTraceNorm Φ * traceNorm M + inducedTraceNorm Ψ * traceNorm M :=
        add_le_add (traceNorm_apply_le Φ M) (traceNorm_apply_le Ψ M)
    _ = (inducedTraceNorm Φ + inducedTraceNorm Ψ) * traceNorm M := by ring

theorem inducedTraceNorm_neg_le (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) :
    inducedTraceNorm (-Φ) ≤ inducedTraceNorm Φ :=
  inducedTraceNorm_le (inducedTraceNorm_nonneg Φ) fun M => by
    rw [LinearMap.neg_apply, traceNorm_neg]
    exact traceNorm_apply_le Φ M

theorem inducedTraceNorm_neg (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) :
    inducedTraceNorm (-Φ) = inducedTraceNorm Φ :=
  le_antisymm (inducedTraceNorm_neg_le Φ) (by simpa using inducedTraceNorm_neg_le (-Φ))

theorem inducedTraceNorm_comp_le (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ)
    (Ψ : Matrix Y Y ℂ →ₗ[ℂ] Matrix W W ℂ) :
    inducedTraceNorm (Ψ ∘ₗ Φ) ≤ inducedTraceNorm Ψ * inducedTraceNorm Φ := by
  refine inducedTraceNorm_le (mul_nonneg (inducedTraceNorm_nonneg Ψ) (inducedTraceNorm_nonneg Φ))
    fun M => ?_
  calc traceNorm ((Ψ ∘ₗ Φ) M) = traceNorm (Ψ (Φ M)) := rfl
    _ ≤ inducedTraceNorm Ψ * traceNorm (Φ M) := traceNorm_apply_le Ψ (Φ M)
    _ ≤ inducedTraceNorm Ψ * (inducedTraceNorm Φ * traceNorm M) :=
        mul_le_mul_of_nonneg_left (traceNorm_apply_le Φ M) (inducedTraceNorm_nonneg Ψ)
    _ = inducedTraceNorm Ψ * inducedTraceNorm Φ * traceNorm M := by ring

end

end QCertBench.DIAMOND
