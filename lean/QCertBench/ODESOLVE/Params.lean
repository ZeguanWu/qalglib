import QCertBench.ODESOLVE.Statement

/-!
# ODESOLVE: the choice of `k` (BCOW17 p. 14)

"This choice of `k` ensures that `(k+1)! ≥ Ω`. Moreover, since `Ω ≥ 70`, `k ≥ 5`." The source gives no
derivation; these are local steps (`ITEM.md`, R5). With `L = ln Ω ≥ ln 70 > 4.15`, `ℓ = ln L > 0` and
`x = 2L/ℓ`, `k = ⌊x⌋`:
* `k ≥ 5`: `ln L ≤ ln 4 + L/4 − 1`, so `5ℓ ≤ 1.25L + 1.94 ≤ 2L`.
* `(k+1)! ≥ Ω`: `n! ≥ nⁿ/eⁿ` (`Real.pow_div_factorial_le_exp`) and `n = k + 1 > x`, so
  `ln n! ≥ n(ln n − 1) ≥ x(ln x − 1) = (2L/ℓ)(ln 2 + ℓ − ln ℓ − 1) ≥ L`, the last step being
  `ℓ/2 − 1 − ln(ℓ/2) ≥ 0`.
-/

namespace QCertBench.ODESOLVE

open Real

noncomputable section

lemma log_seventy_gt : (4.15 : ℝ) < log 70 := by
  have h64 : log 64 = 6 * log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
  have h1 : log 64 ≤ log 70 := Real.log_le_log (by norm_num) (by norm_num)
  have h2 := Real.log_two_gt_d9
  linarith

lemma log_four_lt : log 4 < 1.3863 := by
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_two_lt_d9
  linarith

/-- `k ≥ 5` and `(k+1)! ≥ Ω` for `Ω ≥ 70`. -/
theorem parameters : Parameters := by
  intro Ω hΩ
  set L := log Ω with hLdef
  set ℓ := log L with hℓdef
  have hΩ0 : 0 < Ω := by linarith
  have hL : 4.15 < L := log_seventy_gt.trans_le (Real.log_le_log (by norm_num) hΩ)
  have hL0 : 0 < L := by linarith
  have hℓ0 : 0 < ℓ := Real.log_pos (by linarith)
  set x := 2 * L / ℓ with hxdef
  have hk : kOrder Ω = ⌊x⌋₊ := rfl
  -- `k ≥ 5`
  have h5 : (5 : ℝ) ≤ x := by
    have h1 : log (L / 4) ≤ L / 4 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hL0.ne' (by norm_num)] at h1
    have h2 := log_four_lt
    rw [hxdef, le_div_iff₀ hℓ0]
    linarith
  refine ⟨by rw [hk]; exact Nat.le_floor (by exact_mod_cast h5), ?_⟩
  -- `(k+1)! ≥ Ω`
  set n := kOrder Ω + 1 with hndef
  have hxn : x < n := by rw [hndef, hk]; push_cast; exact Nat.lt_floor_add_one x
  have hx0 : 0 < x := by linarith
  -- `x(ln x − 1) ≥ L`
  have hlogx : log x = log 2 + ℓ - log ℓ := by
    rw [hxdef, Real.log_div (by positivity) hℓ0.ne', Real.log_mul (by norm_num) hL0.ne']
  have hhalf : log (ℓ / 2) ≤ ℓ / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hℓ0.ne' (by norm_num)] at hhalf
  have hxL : L ≤ x * (log x - 1) := by
    rw [hlogx, hxdef, div_mul_eq_mul_div, le_div_iff₀ hℓ0]
    have hpos : 0 ≤ 2 * (log 2 + ℓ - log ℓ - 1) - ℓ := by linarith
    have e : 2 * L * (log 2 + ℓ - log ℓ - 1) - L * ℓ =
        L * (2 * (log 2 + ℓ - log ℓ - 1) - ℓ) := by ring
    linarith [mul_nonneg hL0.le hpos]
  have hlx : 0 < log x - 1 := by
    by_contra hc
    have : x * (log x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0.le (not_lt.mp hc)
    linarith
  have hn0 : (0 : ℝ) < n := hx0.trans hxn
  have hlogn : log x ≤ log n := Real.log_le_log hx0 hxn.le
  have hnL : L ≤ n * (log n - 1) := by
    calc L ≤ x * (log x - 1) := hxL
      _ ≤ n * (log x - 1) := mul_le_mul_of_nonneg_right hxn.le hlx.le
      _ ≤ n * (log n - 1) := mul_le_mul_of_nonneg_left (by linarith) hn0.le
  -- `n! ≥ exp(n(ln n − 1))`
  have hf := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hF : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hpow : (n : ℝ) ^ n = exp (n * log n) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [hpow, div_le_iff₀ hF] at hf
  have hexp : exp (n * (log n - 1)) ≤ n.factorial := by
    rw [show (n : ℝ) * (log n - 1) = n * log n - n by ring, Real.exp_sub, div_le_iff₀ (exp_pos _)]
    linarith [mul_comm (exp (n : ℝ)) (n.factorial : ℝ)]
  calc Ω = exp L := (Real.exp_log hΩ0).symm
    _ ≤ exp (n * (log n - 1)) := Real.exp_le_exp.2 hnL
    _ ≤ _ := hexp

end

end QCertBench.ODESOLVE
