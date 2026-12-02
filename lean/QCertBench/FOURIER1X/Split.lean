import QCertBench.FOURIER1X.Sums

/-!
# FOURIER1X: the error of `h` (`CKS` (34)–(50))

With `θ_k = xΔ_yz_k`, `r_k = e^{−iθ_k}`, `p_k = e^{−ixy_Jz_k}` (`y_J = JΔ_y`), `e_k = e^{−z_k²/2}`:
* `hFun_split`: summing the geometric series in `j` ((34)), `h(x) = (1/(√(2π)x)) Σ_{|k|≤K} A_k + Σ_{|k|≤K} D_k` with
  `A_k = Δ_z e_k(1 − p_k)` and `D_k = (iΔ_y/√(2π)) Δ_z z_k e_k (1 − p_k)(1/(1−r_k) − 1/(iθ_k))`; at `k = 0` all
  three terms vanish (issue (c)).
* `norm_sum_DK_le`: the term (35), `‖Σ D_k‖ ≤ 4Δ_y`, by the plotted inequality, `|z|e^{−z²/2} ≤ e^{−z²/4}` and
  `Σ_{n=1}^K Δ_z e^{−z_n²/4} ≤ √π` ((39)–(41), issue (d)).
* `hFun_sub_le`: with Lemma 13 at `ω = 0` and `ω = xy_J`, (36)–(38):
  `|h(x) − 1/x| ≤ 4Δ_y + (1/|x|)(2e^{−z_K²/2} + e^{−(xy_J)²/2} + 2q₁/(1−q₁) + 2q₀/(1−q₀))`.
-/

namespace QCertBench.FOURIER1X

open MeasureTheory

noncomputable section

/-- `1 − e^{−iθ} ≠ 0` for `0 < |θ| ≤ 1`. -/
lemma one_sub_exp_ne {θ : ℝ} (h0 : θ ≠ 0) (h1 : |θ| ≤ 1) : 1 - Complex.exp (-Complex.I * (θ : ℂ)) ≠ 0 := by
  obtain ⟨-, hs2⟩ := sin_bounds θ
  have hθ : 0 < |θ| := abs_pos.2 h0
  have h3 : |θ| ^ 3 ≤ |θ| := pow_le_of_le_one (abs_nonneg θ) h1 (by norm_num)
  intro h
  have him : (1 - Complex.exp (-Complex.I * (θ : ℂ))).im = Real.sin θ := by
    rw [exp_neg_I_mul]
    simp [Complex.sin_ofReal_re]
  rw [h, Complex.zero_im] at him
  rw [← him, abs_zero] at hs2
  linarith

/-- `|z| e^{−z²/2} ≤ e^{−z²/4}` (from `|z| ≤ e^{z²/4}`, as in (39)). -/
lemma abs_mul_exp_le (z : ℝ) : |z| * Real.exp (-z ^ 2 / 2) ≤ Real.exp (-z ^ 2 / 4) := by
  have h1 : |z| ≤ Real.exp (z ^ 2 / 4) := by
    have := Real.add_one_le_exp (z ^ 2 / 4)
    nlinarith [sq_abs z, sq_nonneg (|z| - 2), abs_nonneg z]
  calc |z| * Real.exp (-z ^ 2 / 2) ≤ Real.exp (z ^ 2 / 4) * Real.exp (-z ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-z ^ 2 / 4) := by
        rw [← Real.exp_add]
        congr 1
        ring

lemma norm_phase (t : ℝ) : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
  rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

lemma norm_one_sub_phase (t : ℝ) : ‖1 - Complex.exp (-Complex.I * (t : ℂ))‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_phase]
  norm_num

/-- `p_k = e^{−ixy_Jz_k}`. -/
def pK (J : ℕ) (Δy Δz x : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (-Complex.I * ((x * (J * Δy) * gridZ Δz k : ℝ) : ℂ))

/-- `r_k = e^{−ixΔ_yz_k}`. -/
def rK (Δy Δz x : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (-Complex.I * ((x * Δy * gridZ Δz k : ℝ) : ℂ))

/-- `A_k = Δ_z e_k (1 − p_k)`. -/
def AK (J : ℕ) (Δy Δz x : ℝ) (k : ℤ) : ℂ :=
  (Δz : ℂ) * (Real.exp (-(gridZ Δz k) ^ 2 / 2) : ℂ) * (1 - pK J Δy Δz x k)

/-- `D_k = (iΔ_y/√(2π)) Δ_z z_k e_k (1 − p_k)(1/(1 − r_k) − 1/(iθ_k))`. -/
def DK (J : ℕ) (Δy Δz x : ℝ) (k : ℤ) : ℂ :=
  Complex.I * Δy / (Real.sqrt (2 * Real.pi) : ℂ) *
    ((Δz : ℂ) * (gridZ Δz k : ℂ) * (Real.exp (-(gridZ Δz k) ^ 2 / 2) : ℂ)) * (1 - pK J Δy Δz x k) *
      (1 / (1 - rK Δy Δz x k) - 1 / (Complex.I * ((x * Δy * gridZ Δz k : ℝ) : ℂ)))

lemma abs_theta_le {K : ℕ} {Δy Δz x : ℝ} (hx1 : |x| ≤ 1) (hΔy : 0 < Δy) (hΔz : 0 < Δz)
    (hθ : Δy * (K * Δz) ≤ 1) {k : ℤ} (hk : k ∈ Finset.Icc (-(K : ℤ)) K) :
    |x * Δy * gridZ Δz k| ≤ 1 := by
  have hkK : |(k : ℝ)| ≤ K := by
    rw [Finset.mem_Icc] at hk
    have : |k| ≤ (K : ℤ) := abs_le.2 hk
    exact_mod_cast this
  rw [abs_mul, abs_mul, gridZ, abs_mul, abs_of_pos hΔy, abs_of_pos hΔz]
  calc |x| * Δy * (|(k : ℝ)| * Δz) ≤ 1 * Δy * (K * Δz) := by gcongr
    _ ≤ 1 := by linarith

/-- **(34)** and the split of `h` into the terms (35)–(38). -/
lemma hFun_split {J K : ℕ} {Δy Δz x : ℝ} (hx : x ≠ 0) (hx1 : |x| ≤ 1) (hΔy : 0 < Δy) (hΔz : 0 < Δz)
    (hθ : Δy * (K * Δz) ≤ 1) :
    hFun J K Δy Δz x = 1 / ((Real.sqrt (2 * Real.pi) : ℂ) * x) * ∑ k ∈ Finset.Icc (-(K : ℤ)) K, AK J Δy Δz x k +
      ∑ k ∈ Finset.Icc (-(K : ℤ)) K, DK J Δy Δz x k := by
  unfold hFun
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases hz : gridZ Δz k = 0
  · simp [AK, DK, pK, hz]
  · have hθ0 : x * Δy * gridZ Δz k ≠ 0 := mul_ne_zero (mul_ne_zero hx hΔy.ne') hz
    have hr := one_sub_exp_ne hθ0 (abs_theta_le hx1 hΔy hΔz hθ hk)
    have hr' : rK Δy Δz x k ≠ 1 := fun h => hr (by rw [rK] at h; rw [h, sub_self])
    have hpow : ∀ j ∈ Finset.range J, Complex.I / (Real.sqrt (2 * Real.pi) : ℂ) * ((Δy : ℂ) *
        ((Δz : ℂ) * (gridZ Δz k : ℂ) * (Real.exp (-(gridZ Δz k) ^ 2 / 2) : ℂ) *
          Complex.exp (-Complex.I * ((x * gridY Δy j * gridZ Δz k : ℝ) : ℂ)))) =
        (Complex.I / (Real.sqrt (2 * Real.pi) : ℂ) * Δy *
          ((Δz : ℂ) * (gridZ Δz k : ℂ) * (Real.exp (-(gridZ Δz k) ^ 2 / 2) : ℂ))) * rK Δy Δz x k ^ j := by
      intro j _
      rw [rK, ← Complex.exp_nat_mul]
      have : -Complex.I * ((x * gridY Δy j * gridZ Δz k : ℝ) : ℂ) =
          (j : ℂ) * (-Complex.I * ((x * Δy * gridZ Δz k : ℝ) : ℂ)) := by
        unfold gridY
        push_cast
        ring
      rw [this]
      ring
    rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum, geom_sum_eq hr']
    have hpJ : rK Δy Δz x k ^ J = pK J Δy Δz x k := by
      rw [rK, pK, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpJ]
    unfold AK DK
    have hs := sqrt_two_pi_ne
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have hy' : (Δy : ℂ) ≠ 0 := by exact_mod_cast hΔy.ne'
    have hz' : (gridZ Δz k : ℂ) ≠ 0 := by exact_mod_cast hz
    have hr1 : rK Δy Δz x k - 1 ≠ 0 := sub_ne_zero.2 hr'
    have hθc : (x : ℂ) * Δy * (gridZ Δz k : ℂ) ≠ 0 := by
      exact_mod_cast hθ0
    push_cast
    rw [show (1 : ℂ) - rK Δy Δz x k = -(rK Δy Δz x k - 1) by ring]
    field_simp
    ring

/-- `‖D_k‖ ≤ (2Δ_y/√(2π)) Δ_z |z_k| e_k` (the bound of (35)). -/
lemma norm_DK_le {J K : ℕ} {Δy Δz x : ℝ} (hx1 : |x| ≤ 1) (hΔy : 0 < Δy) (hΔz : 0 < Δz)
    (hθ : Δy * (K * Δz) ≤ 1) {k : ℤ} (hk : k ∈ Finset.Icc (-(K : ℤ)) K) :
    ‖DK J Δy Δz x k‖ ≤ 2 * Δy / Real.sqrt (2 * Real.pi) *
      (Δz * |gridZ Δz k| * Real.exp (-(gridZ Δz k) ^ 2 / 2)) := by
  have hs := sqrt_two_pi_pos
  by_cases hz : gridZ Δz k = 0
  · simp [DK, hz]
  by_cases hx : x = 0
  · -- `1/(i·0) = 0` and `1/(1 − 1) = 0` in Lean, so `D_k = 0`
    have h0 : DK J Δy Δz x k = 0 := by simp [DK, rK, hx]
    rw [h0, norm_zero]
    positivity
  have hθ0 : x * Δy * gridZ Δz k ≠ 0 := mul_ne_zero (mul_ne_zero hx hΔy.ne') hz
  have hE := plot_ineq hθ0 (abs_theta_le hx1 hΔy hΔz hθ hk)
  have hP := norm_one_sub_phase (x * (J * Δy) * gridZ Δz k)
  unfold DK
  rw [norm_mul, norm_mul, norm_mul]
  have h1 : ‖Complex.I * (Δy : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ)‖ = Δy / Real.sqrt (2 * Real.pi) := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hΔy.le, Real.norm_of_nonneg hs.le]
  have h2 : ‖(Δz : ℂ) * (gridZ Δz k : ℂ) * (Real.exp (-(gridZ Δz k) ^ 2 / 2) : ℂ)‖ =
      Δz * |gridZ Δz k| * Real.exp (-(gridZ Δz k) ^ 2 / 2) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hΔz.le, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [h1, h2]
  have h3 : 0 ≤ Δz * |gridZ Δz k| * Real.exp (-(gridZ Δz k) ^ 2 / 2) := by positivity
  calc Δy / Real.sqrt (2 * Real.pi) * (Δz * |gridZ Δz k| * Real.exp (-(gridZ Δz k) ^ 2 / 2)) *
        ‖1 - pK J Δy Δz x k‖ * ‖1 / (1 - rK Δy Δz x k) - 1 / (Complex.I * ((x * Δy * gridZ Δz k : ℝ) : ℂ))‖
      ≤ Δy / Real.sqrt (2 * Real.pi) * (Δz * |gridZ Δz k| * Real.exp (-(gridZ Δz k) ^ 2 / 2)) * 2 * 1 := by
        gcongr
        · exact hP
        · exact hE
    _ = 2 * Δy / Real.sqrt (2 * Real.pi) * (Δz * |gridZ Δz k| * Real.exp (-(gridZ Δz k) ^ 2 / 2)) := by ring

/-- **(39)–(40)** without the `k = 0` term: `Σ_{|k|≤K} Δ_z |z_k| e^{−z_k²/2} ≤ 2√π`. -/
lemma sum_abs_gauss_le {Δz : ℝ} (hΔz : 0 < Δz) (K : ℕ) :
    ∑ k ∈ Finset.Icc (-(K : ℤ)) K, Δz * |gridZ Δz k| * Real.exp (-(gridZ Δz k) ^ 2 / 2) ≤
      2 * Real.sqrt Real.pi := by
  set g : ℤ → ℝ := fun k => Δz * |gridZ Δz k| * Real.exp (-(gridZ Δz k) ^ 2 / 2) with hg
  have hgeven : ∀ k, g (-k) = g k := by
    intro k
    simp only [hg, gridZ]
    push_cast
    rw [neg_mul, abs_neg, neg_sq]
  have hsum := sum_Icc_even g hgeven K
  simp only [hg] at hsum
  rw [hsum]
  have h0 : Δz * |gridZ Δz 0| * Real.exp (-(gridZ Δz 0) ^ 2 / 2) = 0 := by simp [gridZ]
  rw [h0, zero_add]
  have hterm : ∀ n ∈ Finset.range K, Δz * |gridZ Δz ((n : ℤ) + 1)| * Real.exp (-(gridZ Δz ((n : ℤ) + 1)) ^ 2 / 2) ≤
      Δz * Real.exp (-(((n : ℝ) + 1) * Δz) ^ 2 / 4) := by
    intro n _
    have := abs_mul_exp_le (gridZ Δz ((n : ℤ) + 1))
    have e : gridZ Δz ((n : ℤ) + 1) = ((n : ℝ) + 1) * Δz := by
      simp [gridZ]
    rw [e] at this ⊢
    nlinarith
  have hS := (Finset.sum_le_sum hterm).trans (sum_le_sqrt_pi hΔz K)
  linarith

/-- **(35)–(41)**: `‖Σ_{|k|≤K} D_k‖ ≤ 4Δ_y`. -/
lemma norm_sum_DK_le {J K : ℕ} {Δy Δz x : ℝ} (hx1 : |x| ≤ 1) (hΔy : 0 < Δy) (hΔz : 0 < Δz)
    (hθ : Δy * (K * Δz) ≤ 1) :
    ‖∑ k ∈ Finset.Icc (-(K : ℤ)) K, DK J Δy Δz x k‖ ≤ 4 * Δy := by
  have hs := sqrt_two_pi_pos
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun k hk => norm_DK_le (J := J) hx1 hΔy hΔz hθ hk).trans ?_
  rw [← Finset.mul_sum]
  have hS := sum_abs_gauss_le hΔz K
  have hpi : Real.sqrt Real.pi ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith [Real.pi_pos])
  have hfrac : Real.sqrt Real.pi / Real.sqrt (2 * Real.pi) ≤ 1 := (div_le_one hs).2 hpi
  calc 2 * Δy / Real.sqrt (2 * Real.pi) *
        ∑ k ∈ Finset.Icc (-(K : ℤ)) K, Δz * |gridZ Δz k| * Real.exp (-(gridZ Δz k) ^ 2 / 2)
      ≤ 2 * Δy / Real.sqrt (2 * Real.pi) * (2 * Real.sqrt Real.pi) := by gcongr
    _ = 4 * Δy * (Real.sqrt Real.pi / Real.sqrt (2 * Real.pi)) := by ring
    _ ≤ 4 * Δy * 1 := by gcongr
    _ = 4 * Δy := by ring

end

end QCertBench.FOURIER1X
