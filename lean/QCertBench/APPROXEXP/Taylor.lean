import QCertBench.APPROXEXP.Statement

/-!
# APPROXEXP: the tail of the Taylor series

`SV14` p. 27, the display after "we use the lower bound `i! ≥ (i/e)^i`, and assume that `t ≥ λe²`":
`e^{−λ} ∑_{i>t} λ^i / i! ≤ e^{−λ} ∑_{i>t} (λe/i)^i ≤ e^{−λ} ∑_{i>t} e^{−i} ≤ e^{−λ−t}`. The source uses the lower
bound on `i!` without proof. It is Mathlib's `Real.pow_div_factorial_le_exp`.
-/

namespace QCertBench.APPROXEXP

noncomputable section

/-- `e⁻¹ < 1/2`. -/
theorem exp_one_inv_lt : (Real.exp 1)⁻¹ < 1 / 2 := by
  rw [inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9)

/-- The Taylor series of `Real.exp`, in the source's form. -/
theorem hasSum_exp (y : ℝ) : HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp y

/-- For `i > t ≥ λe²`: `λ^i / i! ≤ (λe/i)^i ≤ e^{−i}`. -/
theorem term_le {lam : ℝ} {t i : ℕ} (hlam : 0 < lam) (ht : lam * Real.exp 2 ≤ t) (hi : t < i) :
    lam ^ i / (i.factorial : ℝ) ≤ (Real.exp 1)⁻¹ ^ i := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast Nat.zero_lt_of_lt hi
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hfac : (i : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp 1 ^ i := by
    have h := Real.pow_div_factorial_le_exp (x := (i : ℝ)) hi0.le i
    rwa [← Real.exp_one_pow] at h
  have hti : (t : ℝ) ≤ i := by exact_mod_cast hi.le
  have hr : lam / i * Real.exp 1 ≤ (Real.exp 1)⁻¹ := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have h3 : Real.exp 1 * (lam * Real.exp 1) ≤ i := by
      calc Real.exp 1 * (lam * Real.exp 1) = lam * Real.exp 2 := by rw [h2]; ring
        _ ≤ i := ht.trans hti
    rw [div_mul_eq_mul_div, div_le_iff₀ hi0, le_inv_mul_iff₀ he]
    exact h3
  calc lam ^ i / (i.factorial : ℝ) = (lam / i) ^ i * ((i : ℝ) ^ i / (i.factorial : ℝ)) := by
        rw [div_pow]
        field_simp
    _ ≤ (lam / i) ^ i * Real.exp 1 ^ i := by gcongr
    _ = (lam / i * Real.exp 1) ^ i := (mul_pow _ _ _).symm
    _ ≤ (Real.exp 1)⁻¹ ^ i := pow_le_pow_left₀ (by positivity) hr i

/-- **The tail,** for `|y| ≤ λ` and `t ≥ λe²`: the Taylor series of `e^y` cut after degree `t` has error at
most `e^{−t}`. -/
theorem taylor_tail {lam y : ℝ} {t : ℕ} (hlam : 0 < lam) (ht : lam * Real.exp 2 ≤ t) (hy : |y| ≤ lam) :
    |Real.exp y - ∑ i ∈ Finset.range (t + 1), y ^ i / (i.factorial : ℝ)| ≤ Real.exp (-(t : ℝ)) := by
  have hr0 : 0 ≤ (Real.exp 1)⁻¹ := (inv_pos.2 (Real.exp_pos 1)).le
  have hr1 := exp_one_inv_lt
  have h1 : HasSum (fun n : ℕ => y ^ (n + (t + 1)) / ((n + (t + 1)).factorial : ℝ))
      (Real.exp y - ∑ i ∈ Finset.range (t + 1), y ^ i / (i.factorial : ℝ)) :=
    (hasSum_nat_add_iff' (t + 1)).2 (hasSum_exp y)
  have h2 : HasSum (fun n : ℕ => (Real.exp 1)⁻¹ ^ (t + 1) * (Real.exp 1)⁻¹ ^ n)
      ((Real.exp 1)⁻¹ ^ (t + 1) * (1 - (Real.exp 1)⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left _
  have h3 : ‖Real.exp y - ∑ i ∈ Finset.range (t + 1), y ^ i / (i.factorial : ℝ)‖ ≤
      (Real.exp 1)⁻¹ ^ (t + 1) * (1 - (Real.exp 1)⁻¹)⁻¹ := by
    refine h1.norm_le_of_bounded h2 fun n => ?_
    rw [← pow_add, add_comm (t + 1) n, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    refine le_trans ?_ (term_le hlam ht (by omega : t < n + (t + 1)))
    gcongr
  rw [Real.norm_eq_abs] at h3
  refine h3.trans ?_
  have h4 : (Real.exp 1)⁻¹ * (1 - (Real.exp 1)⁻¹)⁻¹ ≤ 1 := by
    have h5 : 0 < 1 - (Real.exp 1)⁻¹ := by linarith
    rw [← div_eq_mul_inv, div_le_one h5]
    linarith
  have h6 : Real.exp (-(t : ℝ)) = (Real.exp 1)⁻¹ ^ t := by
    rw [Real.exp_neg, ← Real.exp_one_pow, inv_pow]
  rw [h6, pow_succ, mul_assoc]
  exact mul_le_of_le_one_right (pow_nonneg hr0 t) h4

end

end QCertBench.APPROXEXP
