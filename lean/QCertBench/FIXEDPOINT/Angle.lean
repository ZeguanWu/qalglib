import QCertBench.FIXEDPOINT.Basic

/-!
# FIXEDPOINT: the HHL angle and its error

Proofs of `AngleRange` (Lin Lin Eq. (4.50)) and `AngleError` (Eq. (4.51), with the error bounded:
the truncation error of `θ̃` and the `1`-Lipschitz bounds `|sin a - sin b| ≤ |a - b|`,
`|cos a - cos b| ≤ |a - b|`).
-/

namespace QCertBench.FIXEDPOINT

/-- **Claim `AngleRange`**. -/
theorem angle_range : AngleRange := by
  intro C lam hC hl
  have hlam : 0 < lam := hC.trans_le hl
  have h0 : 0 < C / lam := div_pos hC hlam
  have h1 : C / lam ≤ 1 := (div_le_one hlam).2 hl
  have hpi := Real.pi_pos
  have hθ : Real.pi * hhlAngle C lam = Real.arcsin (C / lam) := by
    unfold hhlAngle
    field_simp
  refine ⟨h0, h1, fun h => (div_lt_one hlam).2 h, ?_, ?_, ?_, ?_⟩
  · exact div_pos (Real.arcsin_pos.2 h0) hpi
  · unfold hhlAngle
    rw [div_le_iff₀ hpi]
    have := Real.arcsin_le_pi_div_two (C / lam)
    linarith
  · rw [hθ, Real.sin_arcsin (by linarith) h1]
  · rw [hθ, Real.cos_arcsin]

/-- **Claim `AngleError`**. -/
theorem angle_error : AngleError := by
  intro C lam d' hC hl
  obtain ⟨-, -, -, hθ0, hθ1, hs, hc⟩ := angle_range C lam hC hl
  have hθ1' : hhlAngle C lam < 1 := by linarith
  have hle := fracVal_trunc_le (n := d') hθ0.le hθ1'
  have hlt := lt_fracVal_trunc_add (n := d') hθ0.le hθ1'
  have hdiff : |Real.pi * fracVal (trunc d' (hhlAngle C lam)) - Real.pi * hhlAngle C lam| <
      Real.pi / 2 ^ d' := by
    rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos, abs_sub_comm, abs_of_nonneg (by linarith),
      div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
  refine ⟨hle, hlt, ?_, ?_⟩
  · rw [← hs]
    exact (Real.abs_sin_sub_sin_le _ _).trans_lt hdiff
  · rw [← hc]
    exact (Real.abs_cos_sub_cos_le _ _).trans_lt hdiff

end QCertBench.FIXEDPOINT
