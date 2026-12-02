import QCertBench.DYSONTRUNC.Statement

/-!
# DYSONTRUNC: the tail of the exponential series and the choice of `K`

LW18 (A3)–(A5), with the corrections of issues DYST-1 and DYST-2:
* `expTail_le`: `∑_{k≥n} x^k/k! ≤ (xe/n)^n` for `0 ≤ x ≤ n`, the final bound of (A3);
* `pow_le_exp_neg`: the step of (A4)–(A5), through `W(x) ≥ (ln x + 1)/2`, which is
  `v/2 ≤ e^{v/2 − 1}` here;
* `expTail_correctedK_le`, `expTail_printedK_le`: the two values of `K` of the statement give a tail
  at most `ε/2` under their hypotheses.
-/

namespace QCertBench.DYSONTRUNC

open Real Finset
open scoped Nat

/-- `∑_{k≥n} y^k/k! = e^y − ∑_{k<n} y^k/k!`. -/
noncomputable def expTail (n : ℕ) (y : ℝ) : ℝ :=
  exp y - ∑ k ∈ range n, y ^ k / k !

theorem hasSum_exp_real (y : ℝ) : HasSum (fun k : ℕ => y ^ k / (k ! : ℝ)) (exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp y

theorem hasSum_expTail (n : ℕ) (y : ℝ) :
    HasSum (fun k : ℕ => y ^ (k + n) / ((k + n)! : ℝ)) (expTail n y) :=
  (hasSum_nat_add_iff' n).2 (hasSum_exp_real y)

theorem expTail_nonneg (n : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ expTail n y :=
  sub_nonneg.2 (Real.sum_le_exp_of_nonneg hy n)

/-- The final bound of LW18 (A3): `∑_{k≥n} x^k/k! ≤ (x/n)^n ∑_{k≥n} n^k/k! ≤ (xe/n)^n`. -/
theorem expTail_le {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (hxn : x ≤ n) :
    expTail n x ≤ (x * exp 1 / n) ^ n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 := hasSum_expTail n x
  have h2 := (hasSum_expTail n (n : ℝ)).mul_left ((x / n) ^ n)
  have hle := hasSum_le (fun k => ?_) h1 h2
  · refine hle.trans ?_
    have h3 : expTail n (n : ℝ) ≤ exp n :=
      sub_le_self _ (Finset.sum_nonneg fun k _ => by positivity)
    have h4 : (x / n) ^ n * exp n = (x * exp 1 / n) ^ n := by
      have : exp (n : ℝ) = exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
      rw [this, ← mul_pow]
      congr 1
      ring
    rw [← h4]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  · have hk : x ^ (k + n) ≤ (x / n) ^ n * (n : ℝ) ^ (k + n) := by
      have hpow : x ^ k ≤ (n : ℝ) ^ k := pow_le_pow_left₀ hx hxn k
      have heq : (x / n) ^ n * (n : ℝ) ^ (k + n) = (n : ℝ) ^ k * x ^ n := by
        rw [div_pow, pow_add]
        field_simp
      rw [heq, pow_add]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hk (by positivity)

/-- The step of LW18 (A4)–(A5): if `L/c = e^{v−1}` and `n ≥ 2L/v` then `(c/n)^n ≤ e^{−L}`. -/
theorem pow_le_exp_neg {c L v : ℝ} (hc : 0 < c) (hL : 0 < L) (hv : 0 < v)
    (hcv : L / c = exp (v - 1)) {n : ℕ} (hn : 0 < n) (hnL : 2 * L / v ≤ n) :
    (c / n) ^ n ≤ exp (-L) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hLc : L = c * exp (v - 1) := by rw [← hcv]; field_simp
  -- `v/2 ≤ e^{v/2−1}`, the tangent bound behind `W(x) ≥ (ln x + 1)/2`
  have htan : v / 2 ≤ exp (v / 2 - 1) := by
    have := Real.add_one_le_exp (v / 2 - 1)
    linarith
  have hsplit : exp (v - 1) = exp (v / 2) * exp (v / 2 - 1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  -- so `c/n ≤ e^{−v/2}`
  have h1 : c / n ≤ exp (-(v / 2)) := by
    rw [Real.exp_neg, div_le_iff₀ hn']
    have h2 : c * exp (v / 2) ≤ n := by
      have h3 : c * exp (v / 2) * (v / 2) ≤ L := by
        rw [hLc, hsplit]
        have : c * exp (v / 2) * (v / 2) ≤ c * exp (v / 2) * exp (v / 2 - 1) :=
          mul_le_mul_of_nonneg_left htan (by positivity)
        linarith [mul_assoc c (exp (v / 2)) (exp (v / 2 - 1))]
      have h4 : c * exp (v / 2) ≤ 2 * L / v := by
        rw [le_div_iff₀ hv]
        linarith
      exact h4.trans hnL
    have hexp := Real.exp_pos (v / 2)
    calc c = c * exp (v / 2) * (exp (v / 2))⁻¹ := by field_simp
      _ ≤ n * (exp (v / 2))⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (exp (v / 2))⁻¹ * n := mul_comm _ _
  have h2 : (c / n) ^ n ≤ exp (-(v / 2)) ^ n := pow_le_pow_left₀ (by positivity) h1 n
  refine h2.trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have h3 : L ≤ n * (v / 2) := by
    rw [div_le_iff₀ hv] at hnL
    linarith
  linarith

/-- `ε ≤ 2^{1−e}` gives `ln(2/ε) ≥ e ln 2`. -/
theorem log_two_div_ge {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ (2 : ℝ) ^ (1 - exp 1)) :
    exp 1 * log 2 ≤ log (2 / ε) := by
  have h1 : log ε ≤ (1 - exp 1) * log 2 := by
    have := Real.log_le_log hε hε2
    rwa [Real.log_rpow (by norm_num)] at this
  rw [Real.log_div (by norm_num) hε.ne']
  linarith

theorem exp_neg_log_two_div {ε : ℝ} (hε : 0 < ε) : exp (-log (2 / ε)) = ε / 2 := by
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- `K = correctedK ε` gives `1 ≤ K` and `∑_{k≥K+1} x^k/k! ≤ ε/2` for `0 ≤ x ≤ ln 2`. -/
theorem expTail_correctedK_le {ε x : ℝ} (hε : 0 < ε) (hε2 : ε ≤ (2 : ℝ) ^ (1 - exp 1))
    (hx : 0 ≤ x) (hx2 : x ≤ log 2) :
    1 ≤ correctedK ε ∧ expTail (correctedK ε + 1) x ≤ ε / 2 := by
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hlog2l : (1 : ℝ) / 2 < log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2u : log 2 < 1 := by linarith [Real.log_two_lt_d9]
  set L := log (2 / ε) with hLdef
  have hLge : exp 1 * log 2 ≤ L := log_two_div_ge hε hε2
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hLge
  set a := L / log 2 with ha
  have hae : exp 1 ≤ a := by rwa [ha, le_div_iff₀ hlog2]
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) hae
  set v := log a with hv
  have hv1 : 1 ≤ v := by
    rw [hv, Real.le_log_iff_exp_le ha0]
    exact hae
  have hv0 : 0 < v := by linarith
  have hq : 1 < 2 * L / v := by
    rw [lt_div_iff₀ hv0]
    have h1 : v ≤ a - 1 := Real.log_le_sub_one_of_pos ha0
    have h2 : a * log 2 = L := by rw [ha]; field_simp
    nlinarith
  have hK1 : 1 ≤ correctedK ε := by
    unfold correctedK
    rw [← hLdef, ← ha, ← hv]
    exact Nat.one_le_ceil_iff.2 (by linarith)
  refine ⟨hK1, ?_⟩
  have hn : 2 * L / v ≤ ((correctedK ε + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil (-1 + 2 * L / v)
    unfold correctedK
    rw [← hLdef, ← ha, ← hv]
    push_cast
    linarith
  have hc : 0 < exp 1 * log 2 := by positivity
  have hcv : L / (exp 1 * log 2) = exp (v - 1) := by
    rw [Real.exp_sub, hv, Real.exp_log ha0, ha]
    field_simp
  have hn1 : (1 : ℝ) ≤ ((correctedK ε + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg (correctedK ε) : (0 : ℝ) ≤ _)]
  have h1 := expTail_le (Nat.succ_pos (correctedK ε)) hx (by linarith)
  have h2 := pow_le_exp_neg hc hL hv0 hcv (Nat.succ_pos (correctedK ε)) hn
  rw [hLdef, exp_neg_log_two_div hε] at h2
  refine h1.trans (le_trans ?_ h2)
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [mul_comm x]
  exact mul_le_mul_of_nonneg_left hx2 (Real.exp_pos 1).le

/-- `K = printedK ε` gives `1 ≤ K` and `∑_{k≥K+1} x^k/k! ≤ ε/2` for `0 ≤ x`, `x e ≤ 1`. -/
theorem expTail_printedK_le {ε x : ℝ} (hε : 0 < ε) (hε2 : ε ≤ (2 : ℝ) ^ (1 - exp 1))
    (hx : 0 ≤ x) (hxe : x * exp 1 ≤ 1) :
    1 ≤ printedK ε ∧ expTail (printedK ε + 1) x ≤ ε / 2 := by
  have hlog2l : (1 : ℝ) / 2 < log 2 := by linarith [Real.log_two_gt_d9]
  have hexp1 : (2 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  set L := log (2 / ε) with hLdef
  have hLge : exp 1 * log 2 ≤ L := log_two_div_ge hε hε2
  have hL1 : 1 ≤ L := by nlinarith
  have hL : 0 < L := by linarith
  set v := log L + 1 with hv
  have hlogL : 0 ≤ log L := Real.log_nonneg hL1
  have hv0 : 0 < v := by linarith
  have hq : 1 < 2 * L / v := by
    rw [lt_div_iff₀ hv0]
    have h1 : log L ≤ L - 1 := Real.log_le_sub_one_of_pos hL
    linarith
  have hK1 : 1 ≤ printedK ε := by
    unfold printedK
    rw [← hLdef, ← hv]
    exact Nat.one_le_ceil_iff.2 (by linarith)
  refine ⟨hK1, ?_⟩
  have hn : 2 * L / v ≤ ((printedK ε + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil (-1 + 2 * L / v)
    unfold printedK
    rw [← hLdef, ← hv]
    push_cast
    linarith
  have hcv : L / 1 = exp (v - 1) := by
    rw [hv, add_sub_cancel_right, Real.exp_log hL, div_one]
  have hxle : x ≤ 1 := by nlinarith
  have hn1 : (1 : ℝ) ≤ ((printedK ε + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg (printedK ε) : (0 : ℝ) ≤ _)]
  have h1 := expTail_le (Nat.succ_pos (printedK ε)) hx (by linarith)
  have h2 := pow_le_exp_neg one_pos hL hv0 hcv (Nat.succ_pos (printedK ε)) hn
  rw [hLdef, exp_neg_log_two_div hε] at h2
  refine h1.trans (le_trans ?_ h2)
  refine pow_le_pow_left₀ (by positivity) ?_ _
  exact div_le_div_of_nonneg_right hxe (by positivity)

end QCertBench.DYSONTRUNC
