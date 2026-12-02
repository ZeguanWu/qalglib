import QCertBench.QMETRO.Statement

/-!
# QMETRO: the scalar claims

* `metropolisIdentity`: `e^{−βe₁} min(1, e^{−β(e₂−e₁)}) = min(e^{−βe₁}, e^{−βe₂})`, which is symmetric
  in `e₁`, `e₂`. This is the step from (29) to (30).
* `failureBound`: the step from (6) to (7). With `x = d² + (1 − d)²`, `d(1 − d) = (1 − x)/2`. The
  maximum of `(1 − x)xⁿ` is at `x = n/(n + 1)`, so `(n + 1)^{n+1}(1 − x)xⁿ ≤ nⁿ`. That follows from
  `n yⁿ⁺¹ − (n + 1)yⁿ + 1 ≥ 0` for `y ≥ 0` (`y = (n + 1)x/n`), proved by induction:
  `G_{n+1}(y) = y G_n(y) + (y − 1)(y^{n+1} − 1)`.
-/

namespace QCertBench.QMETRO

/-- `e^{−βe₁} min(1, e^{−β(e₂−e₁)}) = min(e^{−βe₁}, e^{−βe₂})`. -/
lemma exp_mul_accProb (β e₁ e₂ : ℝ) :
    Real.exp (-β * e₁) * accProb β e₁ e₂ = min (Real.exp (-β * e₁)) (Real.exp (-β * e₂)) := by
  rw [accProb, mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← Real.exp_add]
  congr 2
  ring

theorem metropolisIdentity : MetropolisIdentity := by
  intro β e₁ e₂
  rw [exp_mul_accProb, exp_mul_accProb, min_comm]

/-- `G_n(y) = n yⁿ⁺¹ − (n + 1)yⁿ + 1 ≥ 0` for `y ≥ 0`. -/
lemma g_nonneg (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ (n : ℝ) * y ^ (n + 1) - ((n : ℝ) + 1) * y ^ n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hkey : ((n + 1 : ℕ) : ℝ) * y ^ (n + 1 + 1) - (((n + 1 : ℕ) : ℝ) + 1) * y ^ (n + 1) + 1 =
        y * ((n : ℝ) * y ^ (n + 1) - ((n : ℝ) + 1) * y ^ n + 1) + (y - 1) * (y ^ (n + 1) - 1) := by
      push_cast
      ring
    have hprod : 0 ≤ (y - 1) * (y ^ (n + 1) - 1) := by
      rcases le_total 1 y with h | h
      · exact mul_nonneg (by linarith) (by linarith [one_le_pow₀ h (n := n + 1)])
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (by linarith [pow_le_one₀ hy h (n := n + 1)])
    rw [hkey]
    exact add_nonneg (mul_nonneg hy ih) hprod

/-- `(n + 1)^{n+1}(1 − x)xⁿ ≤ nⁿ` for `n ≥ 1` and `0 ≤ x`. -/
lemma one_sub_mul_pow_le (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    ((n : ℝ) + 1) ^ (n + 1) * ((1 - x) * x ^ n) ≤ (n : ℝ) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set y := ((n : ℝ) + 1) * x / n with hy
  have hy0 : 0 ≤ y := by positivity
  have hG := g_nonneg n hy0
  have hx' : x = (n : ℝ) * y / ((n : ℝ) + 1) := by
    rw [hy]
    field_simp
  rw [hx']
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  rw [div_pow, mul_pow]
  field_simp
  have key : ((n : ℝ) + 1 - n * y) * y ^ n ≤ 1 := by
    rw [pow_succ] at hG
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left key (le_of_lt (pow_pos hn1 (n + 1)))
  have h2 : ((n : ℝ) + 1) ^ (n + 1) = ((n : ℝ) + 1) ^ n * ((n : ℝ) + 1) := pow_succ _ _
  nlinarith [h1, h2]

theorem failureBound : FailureBound := by
  intro n d hn hd0 hd1
  set x := d ^ 2 + (1 - d) ^ 2 with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hdd : d * (1 - d) = (1 - x) / 2 := by rw [hxdef]; ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbound := one_sub_mul_pow_le n hn hx0
  have hrhs : 1 / (2 * ((n : ℝ) + 1)) * (1 / (1 + 1 / (n : ℝ))) ^ n =
      (n : ℝ) ^ n / (2 * ((n : ℝ) + 1) ^ (n + 1)) := by
    rw [show 1 / (1 + 1 / (n : ℝ)) = (n : ℝ) / ((n : ℝ) + 1) by field_simp, div_pow, pow_succ]
    field_simp
  rw [hdd, hrhs, le_div_iff₀ (by positivity)]
  nlinarith [hbound]

end QCertBench.QMETRO
