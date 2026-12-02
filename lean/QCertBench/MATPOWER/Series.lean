import QCertBench.MATPOWER.Lemma52

/-!
# MATPOWER: the series facts of CGJ Corollaries 54–55

* `hasSum_binom`: `(1 + x)^p = ∑_k C(p, k) x^k` for `|x| < 1` (Mathlib's binomial series).
* `hasSum_abs_binom_neg`: `∑_k |C(−c, k)| y^k = (1 − y)^{−c}` for `0 ≤ y < 1` and `c > 0` (CGJ p. 55).
* `sum_abs_binom_le_two`: `∑_{k<n} |C(c, k)| ≤ 2` for `c ∈ [0, 1]` (CGJ p. 56 computes the full sum `2 − f(0) = 2`).
  Here `(−1)^k C(c − 1, k) = multichoose(1 − c, k) ≥ 0`, and `|C(c, k + 1)| = m_k − m_{k+1}` by Pascal's rule, so
  the partial sums telescope to `2 − m_{n−1}`.
* `norm_sub_one_le`: `I/κ ⪯ H ⪯ I` gives `‖H − I‖ ≤ 1 − 1/κ` (CGJ's `r := 1 − 1/κ` with `x₀ = 1`).
-/

namespace QCertBench.MATPOWER

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

/-! ## Binomial coefficients -/

lemma mem_eball_one {x : ℝ} (hx : |x| < 1) : x ∈ Metric.eball (0 : ℝ) 1 := by
  rw [Metric.mem_eball, edist_dist, Real.dist_0_eq_abs, ENNReal.ofReal_lt_one]
  exact hx

lemma hasSum_binom (p : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k => Ring.choose p k * x ^ k) ((1 + x) ^ p) := by
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := p)).hasSum (mem_eball_one hx)
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, zero_add] at h
  exact h

lemma ascPochhammer_eval_nonneg {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, 0 ≤ (ascPochhammer ℝ n).eval x
  | 0 => by simp
  | n + 1 => by
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg (ascPochhammer_eval_nonneg hx n) (by positivity)

lemma multichoose_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ Ring.multichoose x n := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer x n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h0 := ascPochhammer_eval_nonneg hx n
  rw [← h] at h0
  exact (mul_nonneg_iff_of_pos_left hf).1 h0

lemma negOnePow_smul (k : ℕ) (x : ℝ) : Int.negOnePow (k : ℤ) • x = (-1 : ℝ) ^ k * x := by
  rw [Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast]
  push_cast
  rfl

lemma abs_choose_neg {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    |Ring.choose (-c) k| = Ring.choose (c + k - 1) k := by
  rw [Ring.choose_neg, negOnePow_smul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    ← Ring.multichoose_eq]
  exact abs_of_nonneg (multichoose_nonneg hc k)

lemma hasSum_abs_binom_neg {c y : ℝ} (hc : 0 ≤ c) (hy0 : 0 ≤ y) (hy : y < 1) :
    HasSum (fun k => y ^ k * |Ring.choose (-c) k|) (1 / (1 - y) ^ c) := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero c).hasSum
    (mem_eball_one (by rwa [abs_of_nonneg hy0]))
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at h
  convert h using 1
  funext k
  rw [abs_choose_neg hc, mul_comm]

/-- `(−1)^k C(c − 1, k) = multichoose(1 − c, k)`. -/
lemma neg_one_pow_choose_sub_one (c : ℝ) (k : ℕ) :
    (-1 : ℝ) ^ k * Ring.choose (c - 1) k = Ring.multichoose (1 - c) k := by
  have h := Ring.choose_neg (1 - c) k
  rw [neg_sub, negOnePow_smul, ← Ring.multichoose_eq] at h
  rw [h, ← mul_assoc, ← mul_pow]
  simp

lemma abs_choose_succ {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (k : ℕ) :
    |Ring.choose c (k + 1)| = Ring.multichoose (1 - c) k - Ring.multichoose (1 - c) (k + 1) := by
  have hF : ((k : ℝ) + 1) * Ring.choose c (k + 1) = c * Ring.choose (c - 1) k := by
    have h := Ring.choose_smul_choose c (show 1 ≤ k + 1 by omega)
    rw [Nat.choose_one_right, Ring.choose_one_right, Nat.cast_one, Nat.add_sub_cancel,
      nsmul_eq_mul] at h
    rw [← h]
    push_cast
    ring
  have hP : Ring.choose c (k + 1) = Ring.choose (c - 1) k + Ring.choose (c - 1) (k + 1) := by
    have h := Ring.choose_succ_succ (c - 1) k
    rwa [sub_add_cancel] at h
  have t0 := neg_one_pow_choose_sub_one c k
  have t1 := neg_one_pow_choose_sub_one c (k + 1)
  have hm := multichoose_nonneg (show 0 ≤ 1 - c by linarith) k
  have e : (-1 : ℝ) ^ k * Ring.choose c (k + 1) =
      Ring.multichoose (1 - c) k - Ring.multichoose (1 - c) (k + 1) := by
    linear_combination (-1 : ℝ) ^ k * hP + t0 - t1
  have h2 : ((k : ℝ) + 1) * ((-1 : ℝ) ^ k * Ring.choose c (k + 1)) =
      c * Ring.multichoose (1 - c) k := by
    linear_combination (-1 : ℝ) ^ k * hF + c * t0
  have hs : 0 ≤ (-1 : ℝ) ^ k * Ring.choose c (k + 1) := by
    have h3 : 0 ≤ ((k : ℝ) + 1) * ((-1 : ℝ) ^ k * Ring.choose c (k + 1)) := by
      rw [h2]
      exact mul_nonneg hc0 hm
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h3
  rw [← e, ← abs_of_nonneg hs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

lemma sum_abs_binom_le_two {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, |Ring.choose c k| ≤ 2
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ', Finset.sum_congr rfl fun k _ => abs_choose_succ hc0 hc1 k,
      Finset.sum_range_sub', Ring.choose_zero_right, Ring.multichoose_zero_right, abs_one]
    linarith [multichoose_nonneg (show 0 ≤ 1 - c by linarith) N]

lemma summable_abs_binom {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Summable (fun k => |Ring.choose c k|) ∧ ∑' k, |Ring.choose c k| ≤ 2 :=
  ⟨summable_of_sum_range_le (fun _ => abs_nonneg _) (sum_abs_binom_le_two hc0 hc1),
    Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) (sum_abs_binom_le_two hc0 hc1)⟩

/-- `(1 − 1/(2 max(1, c)))^c ≥ 1/2` for `c > 0` (CGJ p. 55's last step). -/
lemma half_le_rpow {c : ℝ} (hc : 0 < c) : 1 / 2 ≤ (1 - 1 / (2 * max 1 c)) ^ c := by
  rcases le_or_gt c 1 with h | h
  · rw [max_eq_left h]
    have h1 : ((1 : ℝ) - 1 / (2 * 1)) ^ (1 : ℝ) ≤ (1 - 1 / (2 * 1)) ^ c :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h
    rw [Real.rpow_one] at h1
    linarith
  · rw [max_eq_right h.le]
    have h1 := one_add_mul_self_le_rpow_one_add (s := -(1 / (2 * c)))
      (by rw [neg_le_neg_iff, div_le_one (by positivity)]; linarith) (p := c) h.le
    have h2 : 1 + c * -(1 / (2 * c)) = 1 / 2 := by
      field_simp
      ring
    rw [h2, ← sub_eq_add_neg] at h1
    exact h1

/-! ## The spectrum of `H` -/

open scoped MatrixOrder in
lemma norm_sub_one_le {s : ℕ} {κ : ℝ} {H : Op s} (hH : H.IsHermitian) (hκ : 1 ≤ κ)
    (h : Sandwiched κ H) : ‖H - (1 : Op s)‖ ≤ 1 - κ⁻¹ := by
  have hr : 0 ≤ 1 - κ⁻¹ := by
    rw [sub_nonneg]
    exact inv_le_one_of_one_le₀ hκ
  have h1 : -(((1 - κ⁻¹ : ℝ) : ℂ) • (1 : Op s)) ≤ H - 1 := by
    rw [Matrix.le_iff]
    have : H - 1 - -(((1 - κ⁻¹ : ℝ) : ℂ) • (1 : Op s)) = H - ((κ⁻¹ : ℝ) : ℂ) • (1 : Op s) := by
      push_cast
      rw [sub_smul, one_smul]
      abel
    rw [this]
    exact h.1
  have h2 : H - 1 ≤ ((1 - κ⁻¹ : ℝ) : ℂ) • (1 : Op s) := by
    rw [Matrix.le_iff]
    have : ((1 - κ⁻¹ : ℝ) : ℂ) • (1 : Op s) - (H - 1) = (1 - H) + ((1 - κ⁻¹ : ℝ) : ℂ) • (1 : Op s) := by
      abel
    rw [this]
    exact h.2.add (PosSemidef.one.smul (Complex.zero_le_real.2 hr))
  have h3 := IsSelfAdjoint.norm_le_max_of_le_of_le h1 h2 (hH.sub isHermitian_one)
  rwa [norm_neg, max_self, norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]
    at h3

end

end QCertBench.MATPOWER
