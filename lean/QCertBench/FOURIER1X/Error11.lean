import QCertBench.FOURIER1X.Split

/-!
# FOURIER1X: the error bound of Lemma 11

`hFun_sub_le`: for `x ≠ 0`, `|x| ≤ 1`, `Δ_yz_K ≤ 1` and `y_J < 2π/Δ_z` (`y_J = JΔ_y`, `z_K = KΔ_z`),
`|h(x) − 1/x| ≤ 4Δ_y + (1/|x|)(2e^{−z_K²/2} + e^{−(xy_J)²/2} + 2q₁/(1−q₁) + 2q₀/(1−q₀))`, with
`q₁ = e^{−(2π/Δ_z − y_J)²/2}` and `q₀ = e^{−(2π/Δ_z)²/2}`.

By Lemma 13 at `ω = 0` and `ω = xy_J`, `Σ_{k∈ℤ} A_k = √(2π)(S₀ − S₁)` with `S₀ = Σ_k e^{−(2πk/Δ_z)²/2}` ((47)) and
`S₁ = Σ_k e^{−(xy_J+2πk/Δ_z)²/2}` ((45)). So `(1/(√(2π)x)) Σ_{|k|≤K} A_k − 1/x = (S₀ − 1)/x − S₁/x − T/(√(2π)x)`, where
`T = Σ_{|k|>K} A_k` ((36)) has `‖T‖ ≤ 4Σ_{n≥0}Δ_z e^{−((n+K+1)Δ_z)²/2} ≤ 4∫_{z_K}^∞ e^{−z²/2} ≤ 2√(2π)e^{−z_K²/2}`
((42)–(44)); `S₁` and `S₀ − 1` are bounded by `S_bound` ((46), (48)–(49)).
-/

namespace QCertBench.FOURIER1X

open MeasureTheory

noncomputable section

lemma norm_AK_le (J : ℕ) {Δy Δz : ℝ} (hΔz : 0 < Δz) (x : ℝ) (k : ℤ) :
    ‖AK J Δy Δz x k‖ ≤ 2 * (Δz * Real.exp (-(gridZ Δz k) ^ 2 / 2)) := by
  unfold AK pK
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hΔz.le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have h := norm_one_sub_phase (x * (J * Δy) * gridZ Δz k)
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Δz * Real.exp (-(gridZ Δz k) ^ 2 / 2))
  linarith

lemma summable_gridGauss {Δz : ℝ} (hΔz : 0 < Δz) :
    Summable (fun k : ℤ => Δz * Real.exp (-(gridZ Δz k) ^ 2 / 2)) := by
  refine Complex.summable_ofReal.mp (((lemma13 0 Δz hΔz).2.1).congr fun k => ?_)
  simp

lemma gridGauss_even (Δz : ℝ) (k : ℤ) :
    Δz * Real.exp (-(gridZ Δz (-k)) ^ 2 / 2) = Δz * Real.exp (-(gridZ Δz k) ^ 2 / 2) := by
  simp [gridZ]

/-- **(42)–(44)**: `‖Σ_{|k|>K} A_k‖ ≤ 2√(2π) e^{−z_K²/2}`. -/
lemma norm_tail_le (J K : ℕ) {Δy Δz : ℝ} (hΔz : 0 < Δz) (x : ℝ) :
    ‖∑' k : ↑((Finset.Icc (-(K : ℤ)) K : Set ℤ)ᶜ), AK J Δy Δz x k‖ ≤
      2 * Real.sqrt (2 * Real.pi) * Real.exp (-((K : ℝ) * Δz) ^ 2 / 2) := by
  have hE := summable_gridGauss hΔz
  have hE2 := hE.mul_left 2
  have hsubB : Summable (fun k : ↑((Finset.Icc (-(K : ℤ)) K : Set ℤ)ᶜ) =>
      2 * (Δz * Real.exp (-(gridZ Δz k) ^ 2 / 2))) := hE2.subtype _
  have hsubN : Summable (fun k : ↑((Finset.Icc (-(K : ℤ)) K : Set ℤ)ᶜ) => ‖AK J Δy Δz x k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_AK_le J hΔz x k) hsubB
  refine (norm_tsum_le_tsum_norm hsubN).trans ?_
  refine (hsubN.tsum_le_tsum (fun (k : ↑((Finset.Icc (-(K : ℤ)) K : Set ℤ)ᶜ)) =>
    norm_AK_le J (Δy := Δy) hΔz x k) hsubB).trans ?_
  have hc := hE.sum_add_tsum_compl (s := Finset.Icc (-(K : ℤ)) K)
  have hev := tsum_sub_sum_Icc (fun k => Δz * Real.exp (-(gridZ Δz k) ^ 2 / 2))
    (gridGauss_even Δz) hE K
  have htail := tail_sum_le hΔz K
  have e : (∑' n : ℕ, Δz * Real.exp (-(gridZ Δz ((n : ℤ) + K + 1)) ^ 2 / 2)) =
      ∑' n : ℕ, Δz * Real.exp (-(((n : ℝ) + K + 1) * Δz) ^ 2 / 2) := by
    congr 1
    funext n
    simp [gridZ]
  rw [e] at hev
  have hg := gauss_tail (a := (K : ℝ) * Δz) (by positivity)
  have hpull : ∑' k : ↑((Finset.Icc (-(K : ℤ)) K : Set ℤ)ᶜ), 2 * (Δz * Real.exp (-(gridZ Δz k) ^ 2 / 2)) =
      2 * ∑' k : ↑((Finset.Icc (-(K : ℤ)) K : Set ℤ)ᶜ), Δz * Real.exp (-(gridZ Δz k) ^ 2 / 2) :=
    tsum_mul_left
  rw [hpull]
  linarith

/-- **`CKS` (34)–(50)**: the error of `h`. -/
lemma hFun_sub_le {J K : ℕ} {Δy Δz x : ℝ} (hx : x ≠ 0) (hx1 : |x| ≤ 1) (hΔy : 0 < Δy) (hΔz : 0 < Δz)
    (hθ : Δy * (K * Δz) ≤ 1) (hb : J * Δy < 2 * Real.pi / Δz) :
    ‖hFun J K Δy Δz x - ((x⁻¹ : ℝ) : ℂ)‖ ≤ 4 * Δy + |x|⁻¹ * (2 * Real.exp (-((K : ℝ) * Δz) ^ 2 / 2) +
      (Real.exp (-(x * (J * Δy)) ^ 2 / 2) + 2 * (Real.exp (-(2 * Real.pi / Δz - J * Δy) ^ 2 / 2) /
        (1 - Real.exp (-(2 * Real.pi / Δz - J * Δy) ^ 2 / 2)))) +
      2 * (Real.exp (-(2 * Real.pi / Δz - 0) ^ 2 / 2) / (1 - Real.exp (-(2 * Real.pi / Δz - 0) ^ 2 / 2)))) := by
  have hs := sqrt_two_pi_pos
  have hsc := sqrt_two_pi_ne
  have hxa : 0 < |x| := abs_pos.2 hx
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  obtain ⟨hS0, -, hE0⟩ := lemma13 0 Δz hΔz
  obtain ⟨hS1, hR1, hE1⟩ := lemma13 (x * (J * Δy)) Δz hΔz
  have hEk := summable_gridGauss hΔz
  -- the two Gaussian sums over `ℤ`
  have hT0 : ∑' k : ℤ, (Δz : ℂ) * (Real.exp (-(gridZ Δz k) ^ 2 / 2) : ℂ) =
      (Real.sqrt (2 * Real.pi) : ℂ) * (∑' k : ℤ, Real.exp (-(0 + 2 * Real.pi * k / Δz) ^ 2 / 2) : ℝ) := by
    rw [hE0]
    have e : (fun k : ℤ => (Δz : ℂ) * (Real.exp (-(gridZ Δz k) ^ 2 / 2) : ℂ)) = fun k : ℤ =>
        (Δz : ℂ) * (Real.exp (-(gridZ Δz k) ^ 2 / 2) : ℂ) * Complex.exp (-Complex.I * ((0 * gridZ Δz k : ℝ) : ℂ)) := by
      funext k
      simp
    rw [e, ← mul_assoc, mul_one_div_cancel hsc, one_mul]
  have hT1 : ∑' k : ℤ, (Δz : ℂ) * (Real.exp (-(gridZ Δz k) ^ 2 / 2) : ℂ) * pK J Δy Δz x k =
      (Real.sqrt (2 * Real.pi) : ℂ) *
        (∑' k : ℤ, Real.exp (-(x * (J * Δy) + 2 * Real.pi * k / Δz) ^ 2 / 2) : ℝ) := by
    rw [hE1, ← mul_assoc, mul_one_div_cancel hsc, one_mul]
    rfl
  have hA_sum : Summable (AK J Δy Δz x) :=
    Summable.of_norm_bounded (hEk.mul_left 2) fun k => norm_AK_le J hΔz x k
  have hAtsum : ∑' k : ℤ, AK J Δy Δz x k =
      (Real.sqrt (2 * Real.pi) : ℂ) * (∑' k : ℤ, Real.exp (-(0 + 2 * Real.pi * k / Δz) ^ 2 / 2) : ℝ) -
        (Real.sqrt (2 * Real.pi) : ℂ) *
          (∑' k : ℤ, Real.exp (-(x * (J * Δy) + 2 * Real.pi * k / Δz) ^ 2 / 2) : ℝ) := by
    have h1 : Summable (fun k : ℤ => (Δz : ℂ) * (Real.exp (-(gridZ Δz k) ^ 2 / 2) : ℂ)) :=
      (Complex.summable_ofReal.mpr hEk).congr fun k => by simp
    have h2 : Summable (fun k : ℤ => (Δz : ℂ) * (Real.exp (-(gridZ Δz k) ^ 2 / 2) : ℂ) * pK J Δy Δz x k) :=
      hR1
    have e : AK J Δy Δz x = fun k => (Δz : ℂ) * (Real.exp (-(gridZ Δz k) ^ 2 / 2) : ℂ) -
        (Δz : ℂ) * (Real.exp (-(gridZ Δz k) ^ 2 / 2) : ℂ) * pK J Δy Δz x k := by
      funext k
      unfold AK
      ring
    rw [e, h1.tsum_sub h2, hT0, hT1]
  have hsplit := hA_sum.sum_add_tsum_compl (s := Finset.Icc (-(K : ℤ)) K)
  have hTn := norm_tail_le J K (Δy := Δy) hΔz x
  have hDn := norm_sum_DK_le (J := J) hx1 hΔy hΔz hθ
  -- `S₀` and `S₁`
  have hb0 : (0 : ℝ) < 2 * Real.pi / Δz := by positivity
  have hS0u := S_bound (ω := 0) (b := 0) hΔz (by simp) le_rfl hb0
  have hS0l : 1 ≤ ∑' k : ℤ, Real.exp (-(0 + 2 * Real.pi * k / Δz) ^ 2 / 2) := by
    have := hS0.le_tsum 0 (fun j _ => (Real.exp_pos _).le)
    simpa using this
  have hJy : 0 ≤ (J : ℝ) * Δy := by positivity
  have hS1u := S_bound (ω := x * (J * Δy)) (b := J * Δy) hΔz
    (by rw [abs_mul, abs_of_nonneg hJy]; nlinarith [abs_nonneg x]) hJy hb
  have hS1p : 0 ≤ ∑' k : ℤ, Real.exp (-(x * (J * Δy) + 2 * Real.pi * k / Δz) ^ 2 / 2) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  -- the identity for `h − 1/x`
  set S0 := ∑' k : ℤ, Real.exp (-(0 + 2 * Real.pi * k / Δz) ^ 2 / 2) with hS0def
  set S1 := ∑' k : ℤ, Real.exp (-(x * (J * Δy) + 2 * Real.pi * k / Δz) ^ 2 / 2) with hS1def
  set T := ∑' k : ↑((Finset.Icc (-(K : ℤ)) K : Set ℤ)ᶜ), AK J Δy Δz x k with hTdef
  set SD := ∑ k ∈ Finset.Icc (-(K : ℤ)) K, DK J Δy Δz x k with hSDdef
  have hid : hFun J K Δy Δz x - ((x⁻¹ : ℝ) : ℂ) =
      ((S0 - 1 : ℝ) : ℂ) / x - (S1 : ℂ) / x - T / ((Real.sqrt (2 * Real.pi) : ℂ) * x) + SD := by
    rw [hFun_split hx hx1 hΔy hΔz hθ]
    have hIcc : ∑ k ∈ Finset.Icc (-(K : ℤ)) K, AK J Δy Δz x k =
        (Real.sqrt (2 * Real.pi) : ℂ) * S0 - (Real.sqrt (2 * Real.pi) : ℂ) * S1 - T := by
      rw [← hAtsum, ← hsplit]
      ring
    rw [hIcc]
    push_cast
    field_simp
    ring
  rw [hid]
  have hn1 : ‖((S0 - 1 : ℝ) : ℂ) / x‖ ≤ |x|⁻¹ * (2 * (Real.exp (-(2 * Real.pi / Δz - 0) ^ 2 / 2) /
      (1 - Real.exp (-(2 * Real.pi / Δz - 0) ^ 2 / 2)))) := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hxa.le)
    simp only [neg_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero] at hS0u
    linarith
  have hn2 : ‖(S1 : ℂ) / x‖ ≤ |x|⁻¹ * (Real.exp (-(x * (J * Δy)) ^ 2 / 2) +
      2 * (Real.exp (-(2 * Real.pi / Δz - J * Δy) ^ 2 / 2) /
        (1 - Real.exp (-(2 * Real.pi / Δz - J * Δy) ^ 2 / 2)))) := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hS1p, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hS1u (inv_nonneg.2 hxa.le)
  have hn3 : ‖T / ((Real.sqrt (2 * Real.pi) : ℂ) * x)‖ ≤ |x|⁻¹ * (2 * Real.exp (-((K : ℝ) * Δz) ^ 2 / 2)) := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs.le,
      Real.norm_eq_abs, div_le_iff₀ (by positivity)]
    calc ‖T‖ ≤ 2 * Real.sqrt (2 * Real.pi) * Real.exp (-((K : ℝ) * Δz) ^ 2 / 2) := hTn
      _ = |x|⁻¹ * (2 * Real.exp (-((K : ℝ) * Δz) ^ 2 / 2)) * (Real.sqrt (2 * Real.pi) * |x|) := by
        field_simp
  calc ‖((S0 - 1 : ℝ) : ℂ) / x - (S1 : ℂ) / x - T / ((Real.sqrt (2 * Real.pi) : ℂ) * x) + SD‖
      ≤ ‖((S0 - 1 : ℝ) : ℂ) / x‖ + ‖(S1 : ℂ) / x‖ + ‖T / ((Real.sqrt (2 * Real.pi) : ℂ) * x)‖ + ‖SD‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ _ := by
        rw [hSDdef] at hDn ⊢
        nlinarith [hn1, hn2, hn3, hDn]

end

end QCertBench.FOURIER1X
