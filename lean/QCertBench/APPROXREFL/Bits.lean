import QCertBench.APPROXREFL.Statement

/-!
# APPROXREFL: the number of estimate qubits and the register

* `estimateBits`: `s = ⌈log₂(2π/Δ)⌉` has `2^s ≥ 2π/Δ`, and `log₂(1/Δ) ≤ s < log₂(2π) + log₂(1/Δ) + 1`
  with `log₂(2π) ≤ 3` (`2π ≤ 8`).
* `register`: `n² ≤ 2^{2⌈log₂ n⌉}`.
-/

namespace QCertBench.APPROXREFL

open QCertBench.CIRCUIT

noncomputable section

/-- **The choice of `s`.** -/
theorem estimateBits : EstimateBits := by
  intro Δ hΔ hΔπ
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hr : 2 ≤ 2 * Real.pi / Δ := by
    rw [le_div_iff₀ hΔ]
    linarith
  set x := Real.logb 2 (2 * Real.pi / Δ) with hx
  have hxpos : 0 ≤ x := Real.logb_nonneg (by norm_num) (by linarith)
  have hs : x ≤ (sBits Δ : ℝ) := Nat.le_ceil x
  have hs1 : (sBits Δ : ℝ) < x + 1 := Nat.ceil_lt_add_one hxpos
  have hsplit : x = Real.logb 2 (2 * Real.pi) + Real.logb 2 (1 / Δ) := by
    rw [hx, ← Real.logb_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hlog0 : 0 ≤ Real.logb 2 (2 * Real.pi) := Real.logb_nonneg (by norm_num) (by linarith [Real.pi_gt_three])
  have hlog3 : Real.logb 2 (2 * Real.pi) ≤ 3 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    have : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
    rw [this]
    linarith
  refine ⟨?_, by linarith, by linarith⟩
  have hpow : 2 * Real.pi / Δ ≤ (2 : ℝ) ^ sBits Δ := by
    have h1 : (2 : ℝ) ^ x = 2 * Real.pi / Δ := Real.rpow_logb (by norm_num) (by norm_num)
      (by positivity)
    rw [← h1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
  rw [div_le_iff₀ hΔ] at hpow
  exact hpow

/-- **The register**: `ℂ^{X×X}` has an encoding in `2⌈log₂ n⌉` qubits. -/
theorem register : Register := by
  intro X _
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  set n := Fintype.card X
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) n
  calc n * n ≤ 2 ^ Nat.clog 2 n * 2 ^ Nat.clog 2 n := Nat.mul_le_mul h h
    _ = 2 ^ (2 * Nat.clog 2 n) := by rw [two_mul, pow_add]

end

end QCertBench.APPROXREFL
