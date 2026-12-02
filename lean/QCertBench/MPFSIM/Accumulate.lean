import QCertBench.MPFSIM.Steps

/-!
# MPFSIM: LKW19 (15), (16) and the simulation error

* `eq15`: `U^{r+1} − V^{r+1} = U(U^r − V^r) + (U − V)V^r`, with `‖U‖ ≤ 1 + ε` and `‖V^r‖ ≤ 1`.
* `eq16`: with `x = tλ/r`, `r ≥ tλ/log 2` gives `e^x ≤ 2`, and `r ≥ tλ(8tλ‖a‖₁/(ε(2m+1)!))^{1/(2m)}`
  gives `x^{2m} ≤ ε(2m+1)!/(8tλ‖a‖₁)`; so `ε_{t/r} ≤ 4‖a‖₁x^{2m+1}/(2m+1)! ≤ ε/(2r)`, and
  `ε_{t/r} r (1 + ε_{t/r})^{r−1} ≤ (ε/2)e^{ε/2} ≤ ε`.
* `simulation`: `e^{−iHt} = (e^{−iHt/r})^r`, then (14), (15) and (16).
-/

namespace QCertBench.MPFSIM

open Matrix
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

/-- **LKW19 (15)**: the accumulation over `r` steps. -/
theorem eq15 : Eq15 := by
  intro ι _ _ U V ε r hV hUV
  have hε : 0 ≤ ε := (norm_nonneg _).trans hUV
  have hVn : ∀ n : ℕ, ‖V ^ n‖ ≤ 1 := fun n =>
    QCertBench.HYBRID.norm_le_one_of_mem_unitaryGroup (pow_mem hV n)
  have hU : ‖U‖ ≤ 1 + ε := by
    calc ‖U‖ = ‖(U - V) + V‖ := by rw [sub_add_cancel]
      _ ≤ ‖U - V‖ + ‖V‖ := norm_add_le _ _
      _ ≤ ε + 1 := add_le_add hUV (by simpa using hVn 1)
      _ = 1 + ε := add_comm _ _
  induction r with
  | zero => simp
  | succ r ih =>
    have hdec : U ^ (r + 1) - V ^ (r + 1) = U * (U ^ r - V ^ r) + (U - V) * V ^ r := by
      rw [pow_succ', pow_succ']
      noncomm_ring
    rw [hdec]
    have h1 : ‖U * (U ^ r - V ^ r) + (U - V) * V ^ r‖ ≤
        (1 + ε) * (ε * r * (1 + ε) ^ (r - 1)) + ε * 1 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_mul_le _ _).trans (mul_le_mul hU ih (norm_nonneg _) (by linarith))
      · exact (norm_mul_le _ _).trans (mul_le_mul hUV (hVn r) (norm_nonneg _) hε)
    refine h1.trans ?_
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      simp
    · have hp : (1 + ε) * (1 + ε) ^ (r - 1) = (1 + ε) ^ r := by
        rw [← pow_succ', Nat.sub_add_cancel hr]
      have h1r : 1 ≤ (1 + ε) ^ r := one_le_pow₀ (by linarith)
      rw [Nat.add_sub_cancel]
      push_cast
      calc (1 + ε) * (ε * r * (1 + ε) ^ (r - 1)) + ε * 1
          = ε * r * ((1 + ε) * (1 + ε) ^ (r - 1)) + ε := by ring
        _ = ε * r * (1 + ε) ^ r + ε := by rw [hp]
        _ ≤ ε * r * (1 + ε) ^ r + ε * (1 + ε) ^ r := by nlinarith
        _ = ε * (r + 1) * (1 + ε) ^ r := by ring

/-- **LKW19 (16)**. -/
theorem eq16 : Eq16 := by
  intro t lam A ε m ht hlam hA hε hε1 hm
  set r := steps t lam A ε m with hrdef
  rcases Nat.eq_zero_or_pos r with hr | hr
  · rw [hr]
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    exact hε.le
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hc0 : 0 ≤ t * lam := mul_nonneg ht hlam
  set P := 8 * t * lam * A / (ε * (2 * m + 1)!) with hP
  set X := max (P ^ (1 / (2 * m : ℝ))) (1 / Real.log 2) with hX
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrX : t * lam * X ≤ (r : ℝ) := by
    rw [hrdef]
    exact Nat.le_ceil _
  set x := t * lam / r with hx
  have hx0 : 0 ≤ x := div_nonneg hc0 hrR.le
  have habs : |t / r * lam| = x := by
    rw [abs_of_nonneg (by positivity), hx]
    ring
  have hxlog : x ≤ Real.log 2 := by
    rw [hx, div_le_iff₀ hrR]
    have h1 : t * lam * (1 / Real.log 2) ≤ r :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hc0).trans hrX
    rw [mul_one_div, div_le_iff₀ hlog2] at h1
    linarith
  have hexp : Real.exp x ≤ 2 := by
    calc Real.exp x ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hxlog
      _ = 2 := Real.exp_log (by norm_num)
  have hfac : (0 : ℝ) < (2 * m + 1)! := by exact_mod_cast Nat.factorial_pos _
  -- the step error is at most `ε/(2r)`
  have hstep : stepErr A lam m (t / r) ≤ ε / (2 * r) := by
    unfold stepErr
    rw [habs]
    have hεr : 0 ≤ ε / (2 * r) := by positivity
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · rw [← hA0]
      simpa using hεr
    rcases eq_or_lt_of_le hc0 with hc00 | hcpos
    · have : x = 0 := by rw [hx, ← hc00, zero_div]
      rw [this, zero_pow (Nat.succ_ne_zero _)]
      simpa using hεr
    have hPpos : 0 < P := by
      rw [hP]
      have : 8 * t * lam * A = 8 * (t * lam) * A := by ring
      rw [this]
      positivity
    have hxP : x * P ^ (1 / (2 * m : ℝ)) ≤ 1 := by
      rw [hx, div_mul_eq_mul_div, div_le_one hrR]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hc0).trans hrX
    have hx2m : x ^ (2 * m) * P ≤ 1 := by
      have h1 : (x * P ^ (1 / (2 * m : ℝ))) ^ (2 * m) ≤ 1 :=
        pow_le_one₀ (by positivity) hxP
      rw [mul_pow, ← Real.rpow_natCast (P ^ (1 / (2 * m : ℝ))), ← Real.rpow_mul hPpos.le] at h1
      have hm' : (2 * m : ℝ) ≠ 0 := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        positivity
      have : 1 / (2 * m : ℝ) * ((2 * m : ℕ) : ℝ) = 1 := by
        push_cast
        field_simp
      rw [this, Real.rpow_one] at h1
      exact h1
    have hx2m' : x ^ (2 * m) * (8 * (t * lam) * A) ≤ ε * (2 * m + 1)! := by
      have hP' : P = 8 * (t * lam) * A / (ε * (2 * m + 1)!) := by rw [hP]; ring
      rw [hP', mul_div_assoc', div_le_one (by positivity)] at hx2m
      exact hx2m
    calc 2 * A * x ^ (2 * m + 1) / (2 * m + 1)! * Real.exp x
        ≤ 2 * A * x ^ (2 * m + 1) / (2 * m + 1)! * 2 := by gcongr
      _ = 4 * A * x * x ^ (2 * m) / (2 * m + 1)! := by ring
      _ ≤ 4 * A * x * (ε * (2 * m + 1)! / (8 * (t * lam) * A)) / (2 * m + 1)! := by
          gcongr
          rw [le_div_iff₀ (by positivity)]
          exact hx2m'
      _ = ε / (2 * r) := by
          have ht0 : t ≠ 0 := by rintro rfl; simp at hcpos
          have hl0 : lam ≠ 0 := by rintro rfl; simp at hcpos
          rw [hx]
          field_simp
          try ring
  -- the accumulation factor is at most `2`
  have hs0 : 0 ≤ stepErr A lam m (t / r) := by
    unfold stepErr
    positivity
  have hpow : (1 + stepErr A lam m (t / r)) ^ (r - 1) ≤ 2 := by
    have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hr1 : (((r - 1 : ℕ) : ℝ)) ≤ r := by exact_mod_cast Nat.sub_le r 1
    calc (1 + stepErr A lam m (t / r)) ^ (r - 1) ≤ (1 + ε / (2 * r)) ^ (r - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ Real.exp (ε / (2 * r)) ^ (r - 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (ε / (2 * r))]) _
      _ = Real.exp (((r - 1 : ℕ) : ℝ) * (ε / (2 * r))) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (Real.log 2) := by
          refine Real.exp_le_exp.2 ?_
          calc ((r - 1 : ℕ) : ℝ) * (ε / (2 * r)) ≤ r * (ε / (2 * r)) :=
                mul_le_mul_of_nonneg_right hr1 (by positivity)
            _ = ε / 2 := by field_simp
            _ ≤ Real.log 2 := by linarith
      _ = 2 := Real.exp_log (by norm_num)
  calc stepErr A lam m (t / r) * r * (1 + stepErr A lam m (t / r)) ^ (r - 1)
      ≤ ε / (2 * r) * r * 2 := by
        gcongr
    _ = ε := by
        field_simp

/-- **LKW19 Theorem 2's error bound**, conditional on `TaylorOrder`. -/
theorem simulation : Simulation := by
  intro ι _ _ Γ h hh M a k m hk hord hm hT t ε ht hε hε1
  have hA : 0 ≤ ∑ j, |a j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set r := steps t (lam h) (∑ j, |a j|) ε m with hrdef
  rcases Nat.eq_zero_or_pos r with hr | hr
  · -- no step: `tλ = 0`, so `e^{−iHt} = I`
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hX : 0 < max (((8 * t * lam h * ∑ j, |a j|) / (ε * (2 * m + 1)!)) ^ (1 / (2 * m : ℝ)))
        (1 / Real.log 2) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hc : t * lam h = 0 := by
      have h0 : steps t (lam h) (∑ j, |a j|) ε m = 0 := hr
      unfold steps at h0
      have h1 := Nat.ceil_eq_zero.1 h0
      have h2 : t * lam h ≤ 0 := by
        rcases le_or_gt (t * lam h) 0 with h3 | hneg
        · exact h3
        · have := mul_pos hneg hX
          linarith
      exact le_antisymm h2 (mul_nonneg ht (lam_nonneg h))
    have hE : evolution h t = 1 := by
      rcases mul_eq_zero.1 hc with ht0 | hl0
      · rw [evolution, ht0, zero_smul, NormedSpace.exp_zero]
      · have hz : ∀ γ, h γ = 0 := by
          intro γ
          have := (Finset.sum_eq_zero_iff_of_nonneg fun γ _ => norm_nonneg (h γ)).1 hl0 γ
            (Finset.mem_univ γ)
          exact norm_eq_zero.1 this
        rw [evolution, Finset.sum_eq_zero fun γ _ => hz γ, smul_zero, neg_zero, smul_zero,
          NormedSpace.exp_zero]
    rw [hr, pow_zero, hE, sub_self, norm_zero]
    exact hε.le
  · have hV := evolution_mem_unitaryGroup hh (t / r)
    have hpow : evolution h t = evolution h (t / r) ^ r :=
      TROTTER.exp_smul_eq_pow _ t hr.ne'
    rw [hpow]
    have h14 := eq14 ι Γ h hh M a k m hk hord hT (t / r)
    have h15 := eq15 ι _ _ _ r hV h14
    exact h15.trans (eq16 t (lam h) (∑ j, |a j|) ε m ht (lam_nonneg h) hA hε hε1 hm)

end

end QCertBench.MPFSIM
