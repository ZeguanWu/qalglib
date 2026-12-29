import QAlgLib.YZZUSYN.Statement
import QAlgLib.BLOCKDIL.Sanity

/-!
# YZZUSYN: facts about `L` and `ρ`

`L = n + log₂(1/ε)` is above `n + 1` for `ε < 1/2` (`one_lt_bigL`), so Theorem V.4's hypotheses force `n ≥ 2`
(`two_le_of_hyps`). `ρ = Dg ≥ 1` for every `r ≥ 0` and `k ≥ 1` (`one_le_rho`).
-/

namespace QAlgLib.YZZUSYN

noncomputable section

/-- `log₂(1/ε) > 1` for `0 < ε < 1/2`. -/
lemma one_lt_logb_inv {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) : 1 < Real.logb 2 (1 / ε) := by
  have h2 : (2 : ℝ) < 1 / ε := by
    rw [lt_one_div (by norm_num) hε]
    linarith
  have h := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) h2
  rwa [Real.logb_self_eq_one (by norm_num)] at h

/-- **`L > n + 1`** for `0 < ε < 1/2`. -/
theorem one_lt_bigL (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) : (n : ℝ) + 1 < bigL n ε := by
  have h := one_lt_logb_inv hε hε2
  rw [bigL]
  linarith

/-- **The hypotheses of Theorem V.4 force `n ≥ 2`.** -/
theorem two_le_of_hyps {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hL : bigL n ε ≤ 2 ^ n) :
    2 ≤ n := by
  have h := one_lt_bigL n hε hε2
  by_contra hn
  interval_cases n
  · norm_num at h hL
    linarith
  · norm_num at h hL
    linarith

/-- `n + 2 ≤ 2^n` for `n ≥ 2`. -/
lemma add_two_le_two_pow {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) + 2 ≤ 2 ^ n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h : (j : ℝ) + 1 ≤ 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self
  rw [pow_add]
  push_cast
  nlinarith

/-- `ρ ≥ 1` for every `r ≥ 0` and `k ≥ 1`. -/
lemma one_le_rho (r k : ℕ) : 1 ≤ BLOCKDIL.rho r k := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h := BLOCKDIL.two_le_Cflat_mul (0 + k)
    rw [BLOCKDIL.rho, pow_zero, one_mul, BLOCKFLAT.flatBound, show (2 : ℝ) ^ k / 2 ^ (0 + k) = 1 by
      rw [zero_add, div_self (by positivity)], Real.sqrt_one, mul_one]
    exact le_min le_rfl (by linarith)
  · linarith [BLOCKDIL.two_le_rho (r := r) (k := k) hr]

end

end QAlgLib.YZZUSYN
