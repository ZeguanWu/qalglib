import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Real.Sqrt

/-!
# GKWLOWER: the real-number steps of the counting argument and of the reduction

Item `GKWLOWER` (`items/GKWLOWER/ITEM.md`). Routine steps of the proofs, with no quantum content:

* `log_step`: from the packing bound `(1/(3ε))^{c₁ 4^n} ≤ 2^E` to `c₁ 4^n (log₂(1/ε) − 2) ≤ E`
  (the count of Fact 4.16, GKW24 p. 28, taken at the error `3ε`, issue USYN-20 (i));
* `exponent_le`, `count_arith`: the comparison "`2^{O(n²+t²)} ≥ (1/ε)^{Θ(4^n)}`, which gives
  `t = Ω(2^n √(log(1/ε)))`" (GKW24 p. 28), with explicit constants and with the sum over the
  numbers `t < T` of magic states (ITEM.md R10);
* `sqrt_logb_le`, `pow_mul_sqrt_le`: the change of error `δ = √(6ε)` of Claim 4.11 in the reduction
  (GKW24 p. 26).
-/

namespace QAlgLib.GKWLOWER

/-- **The logarithm of the packing bound.** If `(1/(3ε))^{c₁ 4^n} ≤ 2^E` then
`c₁ (2^n)² (log₂(1/ε) − 2) ≤ E`; it uses `log₂ 3 ≤ 2`. -/
theorem log_step {c₁ ε E : ℝ} {n : ℕ} (hc₁ : 0 < c₁) (hε : 0 < ε)
    (h : (1 / (3 * ε)) ^ (c₁ * (4 : ℝ) ^ n) ≤ (2 : ℝ) ^ E) :
    c₁ * ((2 : ℝ) ^ n) ^ 2 * (Real.logb 2 (1 / ε) - 2) ≤ E := by
  have h0 : 0 < (1 / (3 * ε)) ^ (c₁ * (4 : ℝ) ^ n) := Real.rpow_pos_of_pos (by positivity) _
  have hlog := Real.logb_le_logb_of_le (b := 2) one_lt_two h0 h
  rw [Real.logb_rpow_eq_mul_logb_of_pos (show (0 : ℝ) < 1 / (3 * ε) by positivity),
    Real.logb_rpow two_pos (show (2 : ℝ) ≠ 1 by norm_num)] at hlog
  have h3 : Real.logb 2 (1 / (3 * ε)) = Real.logb 2 (1 / ε) - Real.logb 2 3 := by
    rw [show 1 / (3 * ε) = 1 / ε / 3 by ring, Real.logb_div (show (1 : ℝ) / ε ≠ 0 by positivity)
      (show (3 : ℝ) ≠ 0 by norm_num)]
  have h4 : Real.logb 2 3 ≤ 2 := by
    have h43 : Real.logb 2 3 ≤ Real.logb 2 ((2 : ℝ) ^ 2) :=
      Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two] at h43
    norm_num at h43
    exact h43
  have hx : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hx]
  rw [h3] at hlog
  have hpos : 0 ≤ c₁ * (4 : ℝ) ^ n := by positivity
  have h5 := mul_le_mul_of_nonneg_left h4 hpos
  linarith

/-- **The exponent of the count**, `T + c₀(2n + T)² + (1 + 2(2n + T))T`, is at most
`(4 + 2c₀)T² + (4 + 8c₀)n² + 1`. -/
theorem exponent_le {c0 n τ : ℝ} (hc0 : 0 ≤ c0) :
    τ + c0 * (2 * n + τ) ^ 2 + (1 + 2 * (2 * n + τ)) * τ ≤
      (4 + 2 * c0) * τ ^ 2 + (4 + 8 * c0) * n ^ 2 + 1 := by
  have h : (4 + 2 * c0) * τ ^ 2 + (4 + 8 * c0) * n ^ 2 + 1 -
      (τ + c0 * (2 * n + τ) ^ 2 + (1 + 2 * (2 * n + τ)) * τ) =
      (τ - 1) ^ 2 + c0 * (2 * n - τ) ^ 2 + (2 * n - τ) ^ 2 := by ring
  have h1 := sq_nonneg (τ - 1)
  have h2 := mul_nonneg hc0 (sq_nonneg (2 * n - τ))
  have h3 := sq_nonneg (2 * n - τ)
  linarith

/-- **The comparison of the two counts.** With `c² · 8(2 + c₀) = c₁`, `1 ≤ x` (for `x = 2^n`),
`0 ≤ n ≤ x`, `0 ≤ T ≤ c x √L + 1` and `c₁ x² (L − 2) ≤ E` for the exponent `E` of the count of
canonical forms, `L` is bounded: `c₁ L ≤ 4c₁ + 26 + 24c₀`. -/
theorem count_arith {c0 c₁ c x n L τ E : ℝ} (hc0 : 0 ≤ c0) (hc : 0 ≤ c)
    (hcc : c ^ 2 * (8 * (2 + c0)) = c₁) (hx : 1 ≤ x) (hn : 0 ≤ n) (hnx : n ≤ x) (hL : 0 ≤ L)
    (hτ : 0 ≤ τ) (hτL : τ ≤ c * x * √L + 1)
    (hE : E = τ + c0 * (2 * n + τ) ^ 2 + (1 + 2 * (2 * n + τ)) * τ)
    (hlow : c₁ * x ^ 2 * (L - 2) ≤ E) :
    c₁ * L ≤ 4 * c₁ + 26 + 24 * c0 := by
  have hs0 : 0 ≤ √L := Real.sqrt_nonneg L
  have hss : √L ^ 2 = L := Real.sq_sqrt hL
  have h1 : E ≤ (4 + 2 * c0) * τ ^ 2 + (4 + 8 * c0) * n ^ 2 + 1 := hE ▸ exponent_le hc0
  have hcxs : 0 ≤ c * x * √L := mul_nonneg (mul_nonneg hc (by linarith)) hs0
  have h2 : τ ^ 2 ≤ 2 * (c * x * √L) ^ 2 + 2 := by
    have := mul_le_mul hτL hτL hτ (by linarith)
    nlinarith [sq_nonneg (c * x * √L - 1)]
  have h3 : (c * x * √L) ^ 2 = c ^ 2 * x ^ 2 * L := by rw [mul_pow, mul_pow, hss]
  have h4 : n ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hn hnx 2
  have h5 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have h6 : (4 + 2 * c0) * τ ^ 2 ≤ c₁ / 2 * x ^ 2 * L + (8 + 4 * c0) := by
    have h6' := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 4 + 2 * c0 by linarith)
    rw [h3] at h6'
    have e : (4 + 2 * c0) * (2 * (c ^ 2 * x ^ 2 * L) + 2) =
        c ^ 2 * (8 * (2 + c0)) / 2 * x ^ 2 * L + (8 + 4 * c0) := by ring
    rw [e, hcc] at h6'
    exact h6'
  have h7 : (4 + 8 * c0) * n ^ 2 ≤ (4 + 8 * c0) * x ^ 2 :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  have h8 : (9 + 4 * c0) * 1 ≤ (9 + 4 * c0) * x ^ 2 :=
    mul_le_mul_of_nonneg_left h5 (by linarith)
  have h9 : E ≤ c₁ / 2 * x ^ 2 * L + (13 + 12 * c0) * x ^ 2 := by linarith
  have h10 : x ^ 2 * (c₁ * L - (4 * c₁ + 26 + 24 * c0)) ≤ 0 := by linarith
  have hx2 : 0 < x ^ 2 := by positivity
  by_contra hcon
  rw [not_le] at hcon
  have : 0 < x ^ 2 * (c₁ * L - (4 * c₁ + 26 + 24 * c0)) := mul_pos hx2 (by linarith)
  linarith

/-- **The change of error in the reduction.** For `0 < ε ≤ 1/36` and `δ = √(6ε)`:
`√(log₂(1/ε)) ≤ 2 √(log₂(1/δ))`, since `1/ε ≤ (1/δ)⁴`. -/
theorem sqrt_logb_le {ε : ℝ} (hε : 0 < ε) (hε36 : ε ≤ 1 / 36) :
    √(Real.logb 2 (1 / ε)) ≤ 2 * √(Real.logb 2 (1 / √(6 * ε))) := by
  have h6 : 0 < 6 * ε := by positivity
  have hδ : 0 < √(6 * ε) := Real.sqrt_pos.2 h6
  have hδ2 : √(6 * ε) ^ 2 = 6 * ε := Real.sq_sqrt h6.le
  have hle : 1 / ε ≤ (1 / √(6 * ε)) ^ 4 := by
    rw [div_pow, one_pow, show √(6 * ε) ^ 4 = (√(6 * ε) ^ 2) ^ 2 by ring, hδ2,
      div_le_div_iff₀ hε (show (0 : ℝ) < (6 * ε) ^ 2 by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hε36 hε.le]
  have hlog : Real.logb 2 (1 / ε) ≤ 4 * Real.logb 2 (1 / √(6 * ε)) := by
    have := Real.logb_le_logb_of_le one_lt_two (by positivity) hle
    rw [Real.logb_pow] at this
    exact_mod_cast this
  calc √(Real.logb 2 (1 / ε)) ≤ √(4 * Real.logb 2 (1 / √(6 * ε))) := Real.sqrt_le_sqrt hlog
    _ = 2 * √(Real.logb 2 (1 / √(6 * ε))) := by
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]

/-- **The range of Proposition 4.13 at the error of Claim 4.11.** If `4^n ε ≤ ε₁²/6` then
`2^n √(6ε) ≤ ε₁`. -/
theorem pow_mul_sqrt_le {n : ℕ} {ε ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (h : (4 : ℝ) ^ n * ε ≤ ε₁ ^ 2 / 6) : (2 : ℝ) ^ n * √(6 * ε) ≤ ε₁ := by
  have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hlhs : (2 : ℝ) ^ n * √(6 * ε) = √((4 : ℝ) ^ n * (6 * ε)) := by
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ 4 ^ n by positivity) (6 * ε), h4,
      Real.sqrt_sq (show (0 : ℝ) ≤ 2 ^ n by positivity)]
  rw [hlhs, Real.sqrt_le_left hε₁]
  linarith

end QAlgLib.GKWLOWER
