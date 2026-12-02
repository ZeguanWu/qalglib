import QCertBench.GFEUSELESS.Key
import QCertBench.GFEUSELESS.Sim

/-!
# GFEUSELESS: GFE09 Theorem 1 and the main theorem

`theorem1` proves the claim `Theorem1` (GFE09 Theorem 1 with the time its proof supports, p. 2):
by Eq. (1) one trial succeeds with probability `p > 2^{-δ-1}`; `k = ⌈2^{δ+1} ln(1/p_f)⌉` trials
fail with probability `(1 - p)^k ≤ e^{-pk} ≤ e^{-k 2^{-δ-1}} ≤ p_f` ("`(1 - 2^{-δ-1})^k <
e^{-k 2^{-δ-1}}` … Set `k = 2^{δ+1} ln(1/p_f)`"); each trial takes at most `t + C` steps.

`statement` proves the frozen `Statement` (`Statement.lean`) with no hypothesis.
-/

namespace QCertBench.GFEUSELESS

open QCertBench.CIRCUIT

/-- **GFE09 Theorem 1** (claim `Theorem1`). -/
theorem theorem1 : Theorem1 := by
  intro n Ψ δ Y V C S t p_f hΨ hE hC hV hsucc hpf
  refine ⟨?_, time_coinSim V t hC S _⟩
  rw [cprob_coinSim]
  have hp : (2 : ℝ) ^ (-δ - 1) < S.coins.cprob (solvedWithin V t) :=
    eq1 n Ψ δ Y S _ hΨ hE hV hsucc
  have hp1 : S.coins.cprob (solvedWithin V t) ≤ 1 := Ctrl.cprob_le_one _ _
  have hx : (0 : ℝ) < 2 ^ (-δ - 1) := by positivity
  have hceil : (2 : ℝ) ^ (δ + 1) * Real.log (1 / p_f) ≤ (trials δ p_f : ℝ) := Nat.le_ceil _
  have hprod : (2 : ℝ) ^ (-δ - 1) * 2 ^ (δ + 1) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show -δ - 1 + (δ + 1) = 0 by ring,
      Real.rpow_zero]
  have hk : Real.log (1 / p_f) ≤ 2 ^ (-δ - 1) * (trials δ p_f : ℝ) := by
    calc Real.log (1 / p_f) = 2 ^ (-δ - 1) * (2 ^ (δ + 1) * Real.log (1 / p_f)) := by
          rw [← mul_assoc, hprod, one_mul]
      _ ≤ 2 ^ (-δ - 1) * (trials δ p_f : ℝ) := mul_le_mul_of_nonneg_left hceil hx.le
  have h0 : 0 ≤ 1 - S.coins.cprob (solvedWithin V t) := by linarith
  have h1 : 1 - S.coins.cprob (solvedWithin V t) ≤ Real.exp (-S.coins.cprob (solvedWithin V t)) := by
    linarith [Real.add_one_le_exp (-S.coins.cprob (solvedWithin V t))]
  have hfail : (1 - S.coins.cprob (solvedWithin V t)) ^ trials δ p_f ≤ p_f := by
    calc (1 - S.coins.cprob (solvedWithin V t)) ^ trials δ p_f
        ≤ Real.exp (-S.coins.cprob (solvedWithin V t)) ^ trials δ p_f :=
          pow_le_pow_left₀ h0 h1 _
      _ = Real.exp (-(S.coins.cprob (solvedWithin V t) * (trials δ p_f : ℝ))) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ Real.exp (-(2 ^ (-δ - 1) * (trials δ p_f : ℝ))) :=
          Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hp.le (Nat.cast_nonneg _)))
      _ ≤ Real.exp (-Real.log (1 / p_f)) := Real.exp_le_exp.2 (neg_le_neg hk)
      _ = p_f := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hpf]
  linarith

/-- **The statement of item `GFEUSELESS`**, proved with no hypothesis. -/
theorem statement : Statement :=
  ⟨keyStep, eq1, theorem1⟩

end QCertBench.GFEUSELESS
