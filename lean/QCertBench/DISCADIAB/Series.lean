import QCertBench.DISCADIAB.Statement

/-!
# DISCADIAB: the binomial series of `(1 − x)^{−1/2}` (CAS22 (55), (56))

CAS22 Lemma 9 expands `𝓕_T = (I − (DP_T)²)^{−1/2} = I + ∑_{k≥1} c_k (DP_T)^{2k}` with
`c_k = ∏_{i=1}^k (2i − 1)/(2^k k!)` (55), and uses `∑_k c_k 2k z^{2k−1} = 𝒟₃(z)` (56). Here
`c_k = Ring.choose (k − 1/2) k`, the coefficients of Mathlib's binomial series
(`Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero`), with `c₀ = 1`,
`c_{k+1} = c_k (2k + 1)/(2k + 2)`, and `(2k + 1)c_k` the coefficients for `(1 − x)^{−3/2}`.
-/

namespace QCertBench.DISCADIAB

open Filter Topology

/-- `c_k = ∏_{i=1}^k (2i − 1)/(2^k k!)`, CAS22 (55). -/
noncomputable def cser : ℕ → ℝ
  | 0 => 1
  | k + 1 => cser k * (2 * k + 1) / (2 * k + 2)

@[simp] theorem cser_zero : cser 0 = 1 := rfl

theorem cser_nonneg (k : ℕ) : 0 ≤ cser k := by
  induction k with
  | zero => simp [cser]
  | succ k ih => simp only [cser]; positivity

theorem cser_le_one (k : ℕ) : cser k ≤ 1 := by
  induction k with
  | zero => simp [cser]
  | succ k ih =>
    simp only [cser]
    have := cser_nonneg k
    rw [div_le_one (by positivity)]
    nlinarith

/-- Mathlib's coefficient for `a = 1/2` is `cser`. -/
theorem choose_half (k : ℕ) : Ring.choose ((1 / 2 : ℝ) + k - 1) k = cser k := by
  induction k with
  | zero => simp [cser]
  | succ k ih =>
    have h := Ring.choose_smul_choose ((k : ℝ) + 1 / 2) (Nat.le_add_left 1 k)
    simp only [Nat.choose_one_right, Ring.choose_one_right, Nat.add_sub_cancel] at h
    have e1 : (1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) + 1 / 2 := by push_cast; ring
    have e2 : (k : ℝ) + 1 / 2 - ((1 : ℕ) : ℝ) = (1 / 2 : ℝ) + k - 1 := by push_cast; ring
    rw [e2, ih, nsmul_eq_mul] at h
    rw [e1, cser, eq_div_iff (by positivity)]
    push_cast at h
    linear_combination 2 * h

/-- Mathlib's coefficient for `a = 3/2` is `(2k + 1) c_k`. -/
theorem choose_three_halves (k : ℕ) :
    Ring.choose ((3 / 2 : ℝ) + k - 1) k = (2 * k + 1) * cser k := by
  induction k with
  | zero => simp [cser]
  | succ k ih =>
    have h := Ring.choose_smul_choose ((k : ℝ) + 3 / 2) (Nat.le_add_left 1 k)
    simp only [Nat.choose_one_right, Ring.choose_one_right, Nat.add_sub_cancel] at h
    have e1 : (3 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) + 3 / 2 := by push_cast; ring
    have e2 : (k : ℝ) + 3 / 2 - ((1 : ℕ) : ℝ) = (3 / 2 : ℝ) + k - 1 := by push_cast; ring
    rw [e2, ih, nsmul_eq_mul] at h
    rw [e1, cser, mul_div_assoc', eq_div_iff (by positivity)]
    push_cast at h ⊢
    linear_combination 2 * h

/-- `∑ c_k x^k = (1 − x)^{−1/2}` for `|x| < 1`. -/
theorem hasSum_cser {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k => cser k * x ^ k) (1 / √(1 - x)) := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum
    (y := x) (by rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]; exact ENNReal.ofReal_lt_one.mpr hx)
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    choose_half] at h
  rwa [← Real.sqrt_eq_rpow] at h

/-- `∑ (2k + 1) c_k x^k = (1 − x)^{−3/2}` for `|x| < 1`. -/
theorem hasSum_cser_three {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k => (2 * k + 1) * cser k * x ^ k) (1 / (1 - x) ^ ((3 : ℝ) / 2)) := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (3 / 2)).hasSum
    (y := x) (by rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]; exact ENNReal.ofReal_lt_one.mpr hx)
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    choose_three_halves] at h
  exact h

/-- CAS22 (55) at a scalar: `∑ c_k z^{2k} = 𝒟₁(z)` for `|z| < 1`. -/
theorem hasSum_D₁ {z : ℝ} (hz : |z| < 1) : HasSum (fun k => cser k * z ^ (2 * k)) (D₁ z) := by
  have h2 : |z ^ 2| < 1 := by
    rw [abs_pow]; nlinarith [abs_nonneg z]
  have := hasSum_cser h2
  simpa [D₁, pow_mul] using this

/-- CAS22 (56): `∑_k c_k 2k z^{2k−1} = 𝒟₃(z)` for `0 ≤ z < 1`. -/
theorem hasSum_D₃ {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) :
    HasSum (fun k => cser k * (2 * k) * z ^ (2 * k - 1)) (D₃ z) := by
  have h2 : |z ^ 2| < 1 := by
    rw [abs_pow, abs_of_nonneg h0]; nlinarith
  have h := (hasSum_cser_three h2).mul_left z
  -- reindex: the `k = j + 1` term is `z (2j + 1) c_j z^{2j}`
  have e : ∀ j : ℕ, cser (j + 1) * (2 * ((j + 1 : ℕ) : ℝ)) * z ^ (2 * (j + 1) - 1) =
      z * ((2 * j + 1) * cser j * (z ^ 2) ^ j) := by
    intro j
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, cser, pow_succ, ← pow_mul]
    push_cast
    field_simp
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, mul_zero, zero_mul,
    sub_zero]
  convert h using 1
  · funext j; exact e j
  · simp [D₃, div_eq_mul_inv]

theorem D₁_nonneg (z : ℝ) : 0 ≤ D₁ z := by unfold D₁; positivity

theorem one_le_D₁ {z : ℝ} (hz : |z| < 1) : 1 ≤ D₁ z := by
  have h := hasSum_D₁ hz
  have := h.tsum_eq
  rw [← this]
  calc (1 : ℝ) = cser 0 * z ^ (2 * 0) := by simp [cser]
    _ ≤ ∑' k, cser k * z ^ (2 * k) :=
      h.summable.le_tsum 0 fun k _ => mul_nonneg (cser_nonneg k) (by rw [pow_mul]; positivity)

end QCertBench.DISCADIAB
