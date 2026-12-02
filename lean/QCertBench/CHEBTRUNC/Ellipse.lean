import QCertBench.CHEBTRUNC.Statement

/-!
# CHEBTRUNC — the Bernstein ellipse and the Joukowsky map

`E_ρ` is open, contains `[-1, 1]`, and the Joukowsky map `J(z) = (z + z⁻¹)/2` sends the annulus
`ρ⁻¹ < |z| < ρ` into it (the part of ATAP p. 42's "1-to-2" correspondence that the proof uses).
On the unit circle, `J(e^{iθ}) = cos θ`.
-/

namespace QCertBench.CHEBTRUNC

open Complex

/-- The Joukowsky map `z ↦ (z + z⁻¹)/2`. -/
noncomputable def jouk (z : ℂ) : ℂ := (z + z⁻¹) / 2

lemma isOpen_bernsteinEllipse (ρ : ℝ) : IsOpen (bernsteinEllipse ρ) :=
  isOpen_lt (by fun_prop) continuous_const

lemma one_lt_semimajor {ρ : ℝ} (hρ : 1 < ρ) : 1 < (ρ + ρ⁻¹) / 2 := by
  have h0 : 0 < ρ := by linarith
  have : 2 < ρ + ρ⁻¹ := by
    have h1 : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ h0.ne'
    nlinarith [sq_nonneg (ρ - 1), inv_pos.2 h0]
  linarith

lemma semiminor_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < (ρ - ρ⁻¹) / 2 := by
  have : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  linarith

/-- Real points of `[-1, 1]` lie in `E_ρ`. -/
lemma ofReal_mem_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (x : ℂ) ∈ bernsteinEllipse ρ := by
  have ha := one_lt_semimajor hρ
  have hb := semiminor_pos hρ
  simp only [bernsteinEllipse, Set.mem_ofPred_eq, ofReal_re, ofReal_im, zero_div]
  have hx' : |x| ≤ 1 := abs_le.2 ⟨hx.1, hx.2⟩
  have h1 : |x / ((ρ + ρ⁻¹) / 2)| < 1 := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (ρ + ρ⁻¹) / 2), div_lt_one (by linarith)]
    linarith
  have h2 : (x / ((ρ + ρ⁻¹) / 2)) ^ 2 < 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (x / ((ρ + ρ⁻¹) / 2))]
  simpa using h2

/-- The key inequality: for `ρ⁻¹ < r < ρ`, `(r - r⁻¹)² < (ρ - ρ⁻¹)²`. -/
lemma sq_sub_inv_lt {ρ r : ℝ} (hρ : 1 < ρ) (hr : 0 < r) (h1 : ρ⁻¹ < r) (h2 : r < ρ) :
    (r - r⁻¹) ^ 2 < (ρ - ρ⁻¹) ^ 2 := by
  have h0 : 0 < ρ := by linarith
  have hi1 : ρ⁻¹ < r⁻¹ := inv_strictAnti₀ hr h2
  have hi2 : r⁻¹ < ρ := by
    rw [inv_lt_comm₀ hr h0]; exact h1
  apply sq_lt_sq'
  · linarith
  · linarith

/-- The first scale factor: `((1 + r⁻²)/2 / ((ρ + ρ⁻¹)/2))² < r⁻²`. -/
lemma scale_add_lt {ρ r : ℝ} (hρ : 1 < ρ) (hr : 0 < r) (h1 : ρ⁻¹ < r) (h2 : r < ρ) :
    ((1 + (r ^ 2)⁻¹) / 2 / ((ρ + ρ⁻¹) / 2)) ^ 2 < (r ^ 2)⁻¹ := by
  have h0 : 0 < ρ := by linarith
  have hrinv : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
  have hρinv : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ h0.ne'
  have hsum : 0 < ρ + ρ⁻¹ := by positivity
  have hlt : (r + r⁻¹) ^ 2 < (ρ + ρ⁻¹) ^ 2 := by
    have e1 : (r + r⁻¹) ^ 2 = (r - r⁻¹) ^ 2 + 4 := by linear_combination 4 * hrinv
    have e2 : (ρ + ρ⁻¹) ^ 2 = (ρ - ρ⁻¹) ^ 2 + 4 := by linear_combination 4 * hρinv
    linarith [sq_sub_inv_lt hρ hr h1 h2]
  have e : (1 + (r ^ 2)⁻¹) / 2 / ((ρ + ρ⁻¹) / 2) = (r + r⁻¹) / (ρ + ρ⁻¹) * r⁻¹ := by
    field_simp
  have hq : ((r + r⁻¹) / (ρ + ρ⁻¹)) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (by positivity)]; exact hlt
  rw [e, mul_pow, inv_pow]
  calc ((r + r⁻¹) / (ρ + ρ⁻¹)) ^ 2 * (r ^ 2)⁻¹ < 1 * (r ^ 2)⁻¹ :=
        mul_lt_mul_of_pos_right hq (by positivity)
    _ = (r ^ 2)⁻¹ := one_mul _

/-- The second scale factor: `((1 - r⁻²)/2 / ((ρ - ρ⁻¹)/2))² < r⁻²`. -/
lemma scale_sub_lt {ρ r : ℝ} (hρ : 1 < ρ) (hr : 0 < r) (h1 : ρ⁻¹ < r) (h2 : r < ρ) :
    ((1 - (r ^ 2)⁻¹) / 2 / ((ρ - ρ⁻¹) / 2)) ^ 2 < (r ^ 2)⁻¹ := by
  have hd : 0 < ρ - ρ⁻¹ := by linarith [semiminor_pos hρ]
  have e : (1 - (r ^ 2)⁻¹) / 2 / ((ρ - ρ⁻¹) / 2) = (r - r⁻¹) / (ρ - ρ⁻¹) * r⁻¹ := by
    field_simp
  have hq : ((r - r⁻¹) / (ρ - ρ⁻¹)) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (by positivity)]; exact sq_sub_inv_lt hρ hr h1 h2
  rw [e, mul_pow, inv_pow]
  calc ((r - r⁻¹) / (ρ - ρ⁻¹)) ^ 2 * (r ^ 2)⁻¹ < 1 * (r ^ 2)⁻¹ :=
        mul_lt_mul_of_pos_right hq (by positivity)
    _ = (r ^ 2)⁻¹ := one_mul _

/-- The ellipse inequality for the coordinates of `J(z)`, with `x² + y² = r²`. -/
lemma ellipse_ineq {ρ r x y : ℝ} (hρ : 1 < ρ) (hr : 0 < r) (h1 : ρ⁻¹ < r) (h2 : r < ρ)
    (hxy : x ^ 2 + y ^ 2 = r ^ 2) :
    (x * (1 + (r ^ 2)⁻¹) / 2 / ((ρ + ρ⁻¹) / 2)) ^ 2
      + (y * (1 - (r ^ 2)⁻¹) / 2 / ((ρ - ρ⁻¹) / 2)) ^ 2 < 1 := by
  set A := ((1 + (r ^ 2)⁻¹) / 2 / ((ρ + ρ⁻¹) / 2)) ^ 2 with hA_def
  set B := ((1 - (r ^ 2)⁻¹) / 2 / ((ρ - ρ⁻¹) / 2)) ^ 2 with hB_def
  have hA : A < (r ^ 2)⁻¹ := scale_add_lt hρ hr h1 h2
  have hB : B < (r ^ 2)⁻¹ := scale_sub_lt hρ hr h1 h2
  have e1 : (x * (1 + (r ^ 2)⁻¹) / 2 / ((ρ + ρ⁻¹) / 2)) ^ 2 = x ^ 2 * A := by
    rw [hA_def]; ring
  have e2 : (y * (1 - (r ^ 2)⁻¹) / 2 / ((ρ - ρ⁻¹) / 2)) ^ 2 = y ^ 2 * B := by
    rw [hB_def]; ring
  rw [e1, e2]
  have hr2 : 0 < r ^ 2 := by positivity
  have hsum : x ^ 2 * (r ^ 2)⁻¹ + y ^ 2 * (r ^ 2)⁻¹ = 1 := by
    rw [← add_mul, hxy]; exact mul_inv_cancel₀ hr2.ne'
  have h3 : 0 < x ^ 2 * ((r ^ 2)⁻¹ - A) + y ^ 2 * ((r ^ 2)⁻¹ - B) := by
    have hA' : 0 < (r ^ 2)⁻¹ - A := sub_pos.2 hA
    have hB' : 0 < (r ^ 2)⁻¹ - B := sub_pos.2 hB
    by_cases hx : x = 0
    · have hy : 0 < y ^ 2 := by rw [hx] at hxy; nlinarith
      rw [hx]; simpa using mul_pos hy hB'
    · have hx2 : 0 < x ^ 2 := by positivity
      exact add_pos_of_pos_of_nonneg (mul_pos hx2 hA') (mul_nonneg (sq_nonneg y) hB'.le)
  have e3 : x ^ 2 * A + y ^ 2 * B
      = (x ^ 2 * (r ^ 2)⁻¹ + y ^ 2 * (r ^ 2)⁻¹)
        - (x ^ 2 * ((r ^ 2)⁻¹ - A) + y ^ 2 * ((r ^ 2)⁻¹ - B)) := by ring
  rw [e3, hsum]; linarith

/-- The Joukowsky map sends the annulus `ρ⁻¹ < |z| < ρ` into `E_ρ`. -/
lemma jouk_mem_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ} (h1 : ρ⁻¹ < ‖z‖) (h2 : ‖z‖ < ρ) :
    jouk z ∈ bernsteinEllipse ρ := by
  have h0 : 0 < ρ := by linarith
  have hr : 0 < ‖z‖ := lt_trans (inv_pos.2 h0) h1
  have hn : normSq z = ‖z‖ ^ 2 := (Complex.sq_norm z).symm
  have hxy : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [← hn, normSq_apply]; ring
  have hre : (jouk z).re = z.re * (1 + (‖z‖ ^ 2)⁻¹) / 2 := by
    simp only [jouk, div_ofNat_re, add_re, inv_re, hn]; ring
  have him : (jouk z).im = z.im * (1 - (‖z‖ ^ 2)⁻¹) / 2 := by
    simp only [jouk, div_ofNat_im, add_im, inv_im, hn]; ring
  show (( jouk z).re / ((ρ + ρ⁻¹) / 2)) ^ 2 + ((jouk z).im / ((ρ - ρ⁻¹) / 2)) ^ 2 < 1
  rw [hre, him]
  exact ellipse_ineq hρ hr h1 h2 hxy

/-- On the unit circle, `J(e^{iθ}) = cos θ`. -/
lemma jouk_circleMap (θ : ℝ) : jouk (circleMap 0 1 θ) = (Real.cos θ : ℂ) := by
  have h : circleMap 0 1 θ = exp (θ * I) := by simp [circleMap]
  rw [h, jouk, ofReal_cos, ← exp_neg, show -(↑θ * I) = -↑θ * I by ring]
  have := Complex.two_cos (θ : ℂ)
  linear_combination -this / 2

end QCertBench.CHEBTRUNC
