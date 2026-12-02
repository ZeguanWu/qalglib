import QCertBench.FOURIER1X.Lemma12

/-!
# FOURIER1X: the plotted inequality of (35)

`CKS` p. 13: "Since `|1/(1−e^{−ix}) − 1/(ix)| < 1` for all `x ∈ [−1, 1]` (as is easily verified by plotting the
left-hand side)". Proved here as a local step of Lemma 11's proof (R10; owner look) for `0 < |θ| ≤ 1`, with `≤ 1`:
with `w = e^{−iθ} = cos θ − i sin θ`,
`|1/(1−w) − 1/(iθ)| = |iθ − 1 + w| / (|1 − w| |θ|)`, where
`|iθ − 1 + w| ≤ (1 − cos θ) + |θ − sin θ| ≤ θ²/2 + |θ|³/6` and `|1 − w| ≥ |sin θ| ≥ |θ| − |θ|³/6`.
-/

namespace QCertBench.FOURIER1X

noncomputable section

lemma exp_neg_I_mul (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
  rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

/-- `|θ − sin θ| ≤ |θ|³/6` and `|θ| − |θ|³/6 ≤ |sin θ|`. -/
lemma sin_bounds (θ : ℝ) : |θ - Real.sin θ| ≤ |θ| ^ 3 / 6 ∧ |θ| - |θ| ^ 3 / 6 ≤ |Real.sin θ| := by
  rcases lt_trichotomy θ 0 with h | h | h
  · have h1 := Real.sin_le (le_of_lt (neg_pos.2 h))
    have h2 := Real.sin_gt_sub_cube (neg_pos.2 h)
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_neg h]
    constructor
    · rw [abs_le]
      constructor <;> nlinarith
    · have : |Real.sin θ| ≥ -Real.sin θ := neg_le_abs _
      nlinarith
  · subst h
    simp
  · have h1 := Real.sin_le h.le
    have h2 := Real.sin_gt_sub_cube h
    rw [abs_of_pos h]
    constructor
    · rw [abs_le]
      constructor <;> nlinarith
    · have : |Real.sin θ| ≥ Real.sin θ := le_abs_self _
      nlinarith

/-- **The plotted inequality** (`CKS` (35), R10): `|1/(1 − e^{−iθ}) − 1/(iθ)| ≤ 1` for `0 < |θ| ≤ 1`. -/
lemma plot_ineq {θ : ℝ} (h0 : θ ≠ 0) (h1 : |θ| ≤ 1) :
    ‖1 / (1 - Complex.exp (-Complex.I * (θ : ℂ))) - 1 / (Complex.I * θ)‖ ≤ 1 := by
  obtain ⟨hs1, hs2⟩ := sin_bounds θ
  have hθ : 0 < |θ| := abs_pos.2 h0
  have hc := Real.one_sub_sq_div_two_le_cos (x := θ)
  have hc1 := Real.cos_le_one θ
  rw [exp_neg_I_mul]
  -- `|1 − w| ≥ |sin θ| > 0`
  have hw : |Real.sin θ| ≤ ‖1 - ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ))‖ := by
    refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
    simp [Complex.sin_ofReal_re]
  have hsin : 0 < |Real.sin θ| := by nlinarith [sq_abs θ, abs_nonneg θ]
  have hw0 : (1 - ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ))) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    linarith
  have hθ0 : (Complex.I * θ : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero, h0]
  rw [div_sub_div _ _ hw0 hθ0, norm_div, norm_mul, div_le_one (by positivity)]
  have hN : ‖1 * (Complex.I * θ) - (1 - ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ))) * 1‖ ≤
      (1 - Real.cos θ) + |θ - Real.sin θ| := by
    have e : 1 * (Complex.I * θ) - (1 - ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ))) * 1 =
        ((Real.cos θ - 1 : ℝ) : ℂ) + Complex.I * ((θ - Real.sin θ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hI : ‖Complex.I * (θ : ℂ)‖ = |θ| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hI]
  have hsq : θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
  have h3 : |θ| ^ 3 ≤ |θ| ^ 2 := pow_le_pow_of_le_one (abs_nonneg θ) h1 (by norm_num)
  have h4 : |θ| ^ 4 ≤ |θ| ^ 2 := pow_le_pow_of_le_one (abs_nonneg θ) h1 (by norm_num)
  calc ‖1 * (Complex.I * θ) - (1 - ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ))) * 1‖
      ≤ (1 - Real.cos θ) + |θ - Real.sin θ| := hN
    _ ≤ |θ| ^ 2 / 2 + |θ| ^ 3 / 6 := by nlinarith
    _ ≤ (|θ| - |θ| ^ 3 / 6) * |θ| := by nlinarith
    _ ≤ ‖1 - ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ))‖ * |θ| := by
        apply mul_le_mul_of_nonneg_right (hs2.trans hw) hθ.le

end

end QCertBench.FOURIER1X
