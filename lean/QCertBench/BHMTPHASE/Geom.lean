import QCertBench.QPE.Amp

/-!
# BHMTPHASE: the overlaps as geometric series (BHMT Lemma 10)

The overlap `⟨S_M(ω₀)|S_M(ω₁)⟩` is the normalized geometric series `(1/M) ∑_{y<M} e(v)^y` with
`e(v) = e^{2πiv}` and `v = ω₁ - ω₀` (`geoM`), BHMT's `(1/M) ∑_y e^{2πiΔy}` in the proof of
Lemma 10 (library edge `bhmtphase → geom`, Mathlib's `geom_sum_eq`). This file proves, for every
`M` (QPE's `QPE.geo` is the case `M = 2^m`):
* it depends on `v` only modulo `1`, it is `1` when `v` is an integer, and `v ↦ -v` conjugates it;
* `|(1/M) ∑_y e(v)^y| = |sin(πMv)|/(M |sin(πv)|)` when `e(v) ≠ 1`, so
  `|·|² = sin²(MΔπ)/(M² sin²(Δπ))` with `Δ` the distance from `v` to the nearest integer
  (Lemma 10);
* the upper bound `1/(2MΔ)²` of Theorem 11 (Jordan's inequality, QPE's `two_abs_le_abs_sin`);
* the lower bound `|sin(πMv)|/(Mπ|v|)` (from `|sin πv| ≤ π|v|`), used for the `8/π²` bound.

`e(v)`, Jordan's inequality and `|e(v) - 1| = 2|sin πv|` are QPE's (`QCertBench.QPE.Amp`).
-/

namespace QCertBench.BHMTPHASE

open QCertBench.QPE

noncomputable section

/-- The normalized geometric series `(1/M) ∑_{y<M} e(v)^y`, `e(v) = e^{2πiv}`. -/
def geoM (M : ℕ) (v : ℝ) : ℂ :=
  (M : ℂ)⁻¹ * ∑ y ∈ Finset.range M, ex v ^ y

lemma geoM_add_int (M : ℕ) (v : ℝ) (z : ℤ) : geoM M (v + z) = geoM M v := by
  unfold geoM
  rw [ex_add_int]

lemma geoM_int {M : ℕ} (hM : 0 < M) (z : ℤ) : geoM M z = 1 := by
  unfold geoM
  simp only [ex_int, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 hM.ne')

/-- `e(a)^* = e(-a)`. -/
lemma star_ex (a : ℝ) : star (ex a) = ex (-a) := by
  unfold ex
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

/-- `v ↦ -v` conjugates the series. -/
lemma geoM_neg (M : ℕ) (v : ℝ) : geoM M (-v) = star (geoM M v) := by
  unfold geoM
  rw [star_mul', star_sum, star_inv₀, star_natCast]
  simp only [star_pow, star_ex]

lemma norm_geoM_neg (M : ℕ) (v : ℝ) : ‖geoM M (-v)‖ = ‖geoM M v‖ := by
  rw [geoM_neg, norm_star]

/-- `|(1/M) ∑_{y<M} e(v)^y| = |sin(πMv)|/(M |sin(πv)|)` when `e(v) ≠ 1`. -/
lemma norm_geoM {M : ℕ} {v : ℝ} (h : ex v ≠ 1) :
    ‖geoM M v‖ = |Real.sin (Real.pi * (M * v))| / (M * |Real.sin (Real.pi * v)|) := by
  unfold geoM
  rw [geom_sum_eq h, norm_mul, norm_div, norm_inv, Complex.norm_natCast, ex_pow,
    norm_ex_sub_one, norm_ex_sub_one]
  ring

/-- BHMT Lemma 10's closed form: for `v` no integer, with `Δ = circDist v` the distance from `v`
to the nearest integer, `|(1/M) ∑_y e(v)^y|² = sin²(MΔπ)/(M² sin²(Δπ))`. -/
lemma norm_geoM_sq {M : ℕ} {v : ℝ} (h : circDist v ≠ 0) :
    ‖geoM M v‖ ^ 2 =
      Real.sin (M * circDist v * Real.pi) ^ 2 / (M ^ 2 * Real.sin (circDist v * Real.pi) ^ 2) := by
  set w := v - round v with hw
  have hgw : geoM M v = geoM M w := by
    rw [hw, sub_eq_add_neg, ← Int.cast_neg, geoM_add_int]
  have hw0 : w ≠ 0 := fun h0 => h (by rw [circDist, ← hw, h0, abs_zero])
  have hw1 : |w| ≤ 1 / 2 := abs_sub_round v
  have hc : circDist v = |w| := rfl
  rw [hgw, norm_geoM (ex_ne_one hw0 hw1), hc, div_pow, mul_pow, sq_abs, sq_abs,
    show Real.pi * (M * w) = M * w * Real.pi by ring, show Real.pi * w = w * Real.pi by ring]
  rcases abs_cases w with ⟨ha, -⟩ | ⟨ha, -⟩
  · rw [ha]
  · rw [ha, show (M : ℝ) * -w * Real.pi = -(M * w * Real.pi) by ring, Real.sin_neg, neg_sq,
      show -w * Real.pi = -(w * Real.pi) by ring, Real.sin_neg, neg_sq]

/-- BHMT Theorem 11's bound: for `v` no integer and `M > 0`,
`|(1/M) ∑_y e(v)^y|² ≤ 1/(2MΔ)²` with `Δ = circDist v`. -/
lemma norm_geoM_sq_le {M : ℕ} (hM : 0 < M) {v : ℝ} (h : circDist v ≠ 0) :
    ‖geoM M v‖ ^ 2 ≤ 1 / (2 * M * circDist v) ^ 2 := by
  rw [norm_geoM_sq h]
  set Δ := circDist v with hΔ
  have hΔnn : 0 ≤ Δ := abs_nonneg _
  have hΔ0 : 0 < Δ := lt_of_le_of_ne hΔnn (Ne.symm h)
  have hΔ1 : |Δ| ≤ 1 / 2 := by rw [abs_of_pos hΔ0]; exact abs_sub_round v
  have hJ := two_abs_le_abs_sin hΔ1
  rw [abs_of_pos hΔ0] at hJ
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hs : (2 * Δ) ^ 2 ≤ Real.sin (Δ * Real.pi) ^ 2 := by
    rw [mul_comm Δ, ← sq_abs (Real.sin _)]
    exact pow_le_pow_left₀ (by positivity) hJ 2
  have hden : 0 < (M : ℝ) ^ 2 * Real.sin (Δ * Real.pi) ^ 2 := by
    have : 0 < (2 * Δ) ^ 2 := by positivity
    exact mul_pos (pow_pos hMr 2) (lt_of_lt_of_le this hs)
  calc Real.sin (M * Δ * Real.pi) ^ 2 / ((M : ℝ) ^ 2 * Real.sin (Δ * Real.pi) ^ 2)
      ≤ 1 / ((M : ℝ) ^ 2 * Real.sin (Δ * Real.pi) ^ 2) := by
        apply div_le_div_of_nonneg_right _ hden.le
        rw [sq_le_one_iff_abs_le_one]
        exact Real.abs_sin_le_one _
    _ ≤ 1 / (2 * M * Δ) ^ 2 := by
        apply one_div_le_one_div_of_le (by positivity)
        rw [show (2 * (M : ℝ) * Δ) ^ 2 = (M : ℝ) ^ 2 * (2 * Δ) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- The lower bound used for `8/π²`: for `0 < |v| ≤ 1/2` and `M > 0`,
`|sin(πMv)|/(Mπ|v|) ≤ |(1/M) ∑_y e(v)^y|`. -/
lemma norm_geoM_ge {M : ℕ} (hM : 0 < M) {v : ℝ} (h0 : v ≠ 0) (hv : |v| ≤ 1 / 2) :
    |Real.sin (Real.pi * (M * v))| / (M * (Real.pi * |v|)) ≤ ‖geoM M v‖ := by
  rw [norm_geoM (ex_ne_one h0 hv)]
  have hJ := two_abs_le_abs_sin hv
  have hpos : 0 < |v| := abs_pos.2 h0
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hsin : 0 < |Real.sin (Real.pi * v)| := by linarith
  exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hMr hsin)
    (mul_le_mul_of_nonneg_left (abs_sin_pi_mul_le v) hMr.le)

end

end QCertBench.BHMTPHASE
