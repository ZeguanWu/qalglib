import QCertBench.MINFIND.Statement

/-!
# MINFIND: the sums of Lemma 2

Real-number estimates, with `t = r − 1` the number of items below the threshold:
* `sum_inv_succ_le_log`: `∑_{t=1}^{N−1} 1/(t+1) = H_N − 1 ≤ ln N` (DH's harmonic estimate);
* `lg_mul_log_le`: `lg N · ln N ≤ (7/10) lg² N`, as `ln 2 < 7/10`;
* `term_le`: for `1 ≤ t ≤ N − 1`,
  `searchBound N t / (t+1) ≤ 9√N (1/√t − 1/√(t+1)) + (6/√N)(1/√t)`;
* `sum_searchBound_le`: `∑_{t=1}^{N−1} searchBound N t / (t+1) ≤ (45/4)√N`.

The last is the repaired form of DH's display (reading R4): DH bound the stage-2(b) sum with
`(9/2)√(N/t)`, which is not proved (MIN-5); with `searchBound` in its place the same constant
`45/4` still holds.
-/

namespace QCertBench.MINFIND

open Real

noncomputable section

/-! ## The harmonic part -/

/-- `1/(t+1) ≤ ln(t+1) − ln t` for `t ≥ 1`. -/
theorem inv_succ_le_log_sub {t : ℕ} (ht : 1 ≤ t) :
    1 / ((t : ℝ) + 1) ≤ Real.log ((t : ℝ) + 1) - Real.log t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  rw [← Real.log_div (by positivity) ht'.ne']
  have h := Real.one_sub_inv_le_log_of_pos (x := ((t : ℝ) + 1) / t) (by positivity)
  have e : 1 - (((t : ℝ) + 1) / t)⁻¹ = 1 / ((t : ℝ) + 1) := by
    field_simp
    ring
  linarith

/-- **DH's harmonic estimate**: `∑_{t=1}^{N−1} 1/(t+1) = H_N − 1 ≤ ln N`. -/
theorem sum_inv_succ_le_log (N : ℕ) :
    ∑ t ∈ Finset.Ico 1 N, 1 / ((t : ℝ) + 1) ≤ Real.log N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp
    · rw [Finset.sum_Ico_succ_top (by omega)]
      have := inv_succ_le_log_sub (t := N) h0
      push_cast
      linarith

/-- `lg N · ln N = ln 2 · lg² N ≤ (7/10) lg² N`. -/
theorem lg_mul_log_le (N : ℕ) :
    Real.logb 2 N * Real.log N ≤ 7 / 10 * Real.logb 2 N ^ 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog : Real.log N = Real.logb 2 N * Real.log 2 := by
    rw [Real.logb, div_mul_cancel₀ _ hl2.ne']
  rw [hlog, show Real.logb 2 N * (Real.logb 2 N * Real.log 2) =
    Real.log 2 * Real.logb 2 N ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right hl2'.le (sq_nonneg _)

/-! ## The search part -/

/-- `1/(2√(t+1)) ≤ √(t+1) − √t`, the step of both telescoping sums. -/
theorem half_inv_le_sub_sqrt (t : ℝ) (ht : 0 ≤ t) :
    1 / (2 * Real.sqrt (t + 1)) ≤ Real.sqrt (t + 1) - Real.sqrt t := by
  set a := Real.sqrt t with ha
  set b := Real.sqrt (t + 1) with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = t := Real.sq_sqrt ht
  have hb2 : b ^ 2 = t + 1 := Real.sq_sqrt (by linarith)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]

/-- `∑_{t=1}^{M} 1/√t ≤ 2√M`. -/
theorem sum_inv_sqrt_le (M : ℕ) :
    ∑ t ∈ Finset.Ico 1 (M + 1), 1 / Real.sqrt t ≤ 2 * Real.sqrt M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have h := half_inv_le_sub_sqrt (M : ℝ) (Nat.cast_nonneg M)
    have hb0 : 0 < Real.sqrt ((M : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have e : 1 / Real.sqrt ((M + 1 : ℕ) : ℝ) = 2 * (1 / (2 * Real.sqrt ((M : ℝ) + 1))) := by
      push_cast
      field_simp
    rw [e]
    push_cast
    linarith

/-- `∑_{t=1}^{N−1} (1/√t − 1/√(t+1)) = 1 − 1/√N` for `N ≥ 1`. -/
theorem sum_telescope (N : ℕ) (hN : 1 ≤ N) :
    ∑ t ∈ Finset.Ico 1 N, (1 / Real.sqrt t - 1 / Real.sqrt ((t : ℝ) + 1)) =
      1 - 1 / Real.sqrt N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN, ih]
    push_cast
    ring

/-- The chord bound: `N/√(t(N − t)) ≤ (√N/√t)(1 + 4t/(3N))` for `1 ≤ t ≤ 3N/4`, from
`9N³ ≤ (N − t)(3N + 4t)²`. -/
theorem chord_bound {N t : ℝ} (ht : 1 ≤ t) (h4 : 4 * t ≤ 3 * N) :
    N / Real.sqrt (t * (N - t)) ≤ Real.sqrt N / Real.sqrt t * (1 + 4 * t / (3 * N)) := by
  have hN : 0 < N := by linarith
  have hNt : 0 < N - t := by linarith
  set n := Real.sqrt N with hn
  set a := Real.sqrt t with ha
  set c := Real.sqrt (N - t) with hc
  have hn0 : 0 < n := Real.sqrt_pos.mpr hN
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hc0 : 0 < c := Real.sqrt_pos.mpr hNt
  have hn2 : n ^ 2 = N := Real.sq_sqrt hN.le
  have ha2 : a ^ 2 = t := Real.sq_sqrt (by linarith)
  have hc2 : c ^ 2 = N - t := Real.sq_sqrt hNt.le
  rw [Real.sqrt_mul (by linarith), ← ha, ← hc]
  -- `3N² ≤ n c (3N + 4t)`, by squaring.
  have hpoly : 9 * N ^ 3 ≤ (N - t) * (3 * N + 4 * t) ^ 2 := by
    have h1 : 0 ≤ t * (15 * N ^ 2 - 8 * N * t - 16 * t ^ 2) := by
      apply mul_nonneg (by linarith)
      nlinarith
    nlinarith
  have hkey : 3 * N ^ 2 ≤ n * c * (3 * N + 4 * t) := by
    have hpos : 0 ≤ n * c * (3 * N + 4 * t) := by positivity
    have hsq : (3 * N ^ 2) ^ 2 ≤ (n * c * (3 * N + 4 * t)) ^ 2 := by
      have : (n * c * (3 * N + 4 * t)) ^ 2 = N * ((N - t) * (3 * N + 4 * t) ^ 2) := by
        rw [mul_pow, mul_pow, hn2, hc2]
        ring
      rw [this]
      nlinarith
    nlinarith [sq_nonneg (3 * N ^ 2 - n * c * (3 * N + 4 * t)),
      sq_nonneg (3 * N ^ 2 + n * c * (3 * N + 4 * t))]
  rw [div_le_iff₀ (by positivity)]
  have e : n / a * (1 + 4 * t / (3 * N)) * (a * c) = n * c * (3 * N + 4 * t) / (3 * N) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith

/-- **The per-term bound** of the search part, for `1 ≤ t ≤ N − 1`. -/
theorem term_le {N t : ℕ} (ht : 1 ≤ t) (htN : t + 1 ≤ N) :
    searchBound N t / ((t : ℝ) + 1) ≤
      9 * Real.sqrt N * (1 / Real.sqrt t - 1 / Real.sqrt ((t : ℝ) + 1)) +
        6 / Real.sqrt N * (1 / Real.sqrt t) := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htN' : (t : ℝ) + 1 ≤ N := by exact_mod_cast htN
  have hN : (0 : ℝ) < N := by linarith
  set n := Real.sqrt N with hn
  set a := Real.sqrt t with ha
  set b := Real.sqrt ((t : ℝ) + 1) with hb
  have hn0 : 0 < n := Real.sqrt_pos.mpr hN
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hn2 : n ^ 2 = N := Real.sq_sqrt hN.le
  have ha2 : a ^ 2 = t := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = t + 1 := Real.sq_sqrt (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hbn : b ≤ n := Real.sqrt_le_sqrt htN'
  -- `b − a ≥ 1/(2b)`.
  have hstep : 1 / (2 * b) ≤ b - a := half_inv_le_sub_sqrt t (by linarith)
  have hdiff : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have hsecond : 0 ≤ 6 / n * (1 / a) := by positivity
  unfold searchBound
  split_ifs with h4
  · have h4' : (4 : ℝ) * t ≤ 3 * N := by exact_mod_cast h4
    have hchord := chord_bound ht' h4'
    rw [← hn, ← ha] at hchord
    -- `9N/(2√(t(N−t)))/(t+1) ≤ (9/2)(n/a)(1 + 4t/(3N))/b²`.
    have h1 : 9 * (N : ℝ) / (2 * Real.sqrt (t * ((N : ℝ) - t))) / ((t : ℝ) + 1) ≤
        9 / 2 * (n / a * (1 + 4 * t / (3 * N))) / b ^ 2 := by
      rw [hb2, show 9 * (N : ℝ) / (2 * Real.sqrt (t * ((N : ℝ) - t))) =
        9 / 2 * ((N : ℝ) / Real.sqrt (t * ((N : ℝ) - t))) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hchord (by norm_num))
        (by positivity)
    refine h1.trans ?_
    -- Split into `(9/2) n/(a b²)` and `6a/(n b²)`.
    have e : 9 / 2 * (n / a * (1 + 4 * t / (3 * N))) / b ^ 2 =
        9 / 2 * n / (a * b ^ 2) + 6 * a / (n * b ^ 2) := by
      rw [← ha2, ← hn2]
      field_simp
      ring
    rw [e]
    have hA : 9 / 2 * n / (a * b ^ 2) ≤ 9 * n * (1 / a - 1 / b) := by
      rw [hdiff, div_le_iff₀ (by positivity)]
      have : 1 / (2 * b) * (9 * n) ≤ (b - a) * (9 * n) :=
        mul_le_mul_of_nonneg_right hstep (by positivity)
      have e2 : 9 * n * ((b - a) / (a * b)) * (a * b ^ 2) = (b - a) * (9 * n) * b := by
        field_simp
      rw [e2]
      have e3 : 9 / 2 * n = 1 / (2 * b) * (9 * n) * b := by field_simp
      rw [e3]
      exact mul_le_mul_of_nonneg_right this hb0.le
    have hB : 6 * a / (n * b ^ 2) ≤ 6 / n * (1 / a) := by
      rw [div_le_iff₀ (by positivity)]
      have e2 : 6 / n * (1 / a) * (n * b ^ 2) = 6 * b ^ 2 / a := by field_simp
      rw [e2, le_div_iff₀ ha0]
      nlinarith
    linarith
  · -- `t > 3N/4`: `(3/2)/(t+1) ≤ 9/(2b²) ≤ 9n/(2ab²) ≤ 9n(1/a − 1/b)`.
    have hA : 3 / 2 / ((t : ℝ) + 1) ≤ 9 * n * (1 / a - 1 / b) := by
      rw [hdiff, ← hb2]
      have h1 : 3 / 2 / b ^ 2 ≤ 9 / (2 * b ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h2 : 9 / (2 * b ^ 2) ≤ 9 * n * (1 / (2 * b)) / (a * b) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        field_simp
        nlinarith [mul_le_mul hab hbn hb0.le hb0.le, mul_pos ha0 hb0]
      have h3 : 9 * n * (1 / (2 * b)) / (a * b) ≤ 9 * n * (b - a) / (a * b) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by positivity))
          (by positivity)
      calc 3 / 2 / b ^ 2 ≤ 9 / (2 * b ^ 2) := h1
        _ ≤ 9 * n * (1 / (2 * b)) / (a * b) := h2
        _ ≤ 9 * n * (b - a) / (a * b) := h3
        _ = 9 * n * ((b - a) / (a * b)) := by ring
    linarith

/-- **The search part of Lemma 2**: `∑_{t=1}^{N−1} searchBound N t/(t+1) ≤ (45/4)√N`. -/
theorem sum_searchBound_le (N : ℕ) :
    ∑ t ∈ Finset.Ico 1 N, searchBound N t / ((t : ℝ) + 1) ≤ 45 / 4 * Real.sqrt N := by
  rcases Nat.lt_or_ge N 2 with hN | hN
  · have : Finset.Ico 1 N = ∅ := by
      ext t
      simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false, not_and, not_lt]
      omega
    rw [this, Finset.sum_empty]
    positivity
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by linarith)
  have h1 : ∑ t ∈ Finset.Ico 1 N, searchBound N t / ((t : ℝ) + 1) ≤
      ∑ t ∈ Finset.Ico 1 N, (9 * Real.sqrt N * (1 / Real.sqrt t - 1 / Real.sqrt ((t : ℝ) + 1)) +
        6 / Real.sqrt N * (1 / Real.sqrt t)) :=
    Finset.sum_le_sum fun t ht => by
      simp only [Finset.mem_Ico] at ht
      exact term_le ht.1 (by omega)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_telescope N (by omega)] at h1
  -- `∑_{t=1}^{N−1} 1/√t ≤ 2√(N−1) ≤ 2√N`.
  have h2 : ∑ t ∈ Finset.Ico 1 N, 1 / Real.sqrt t ≤ 2 * Real.sqrt N := by
    have := sum_inv_sqrt_le (N - 1)
    rw [Nat.sub_add_cancel (by omega)] at this
    refine this.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
    exact_mod_cast Nat.sub_le N 1
  have h3 : 6 / Real.sqrt N * ∑ t ∈ Finset.Ico 1 N, 1 / Real.sqrt t ≤ 12 := by
    calc 6 / Real.sqrt N * ∑ t ∈ Finset.Ico 1 N, 1 / Real.sqrt t
        ≤ 6 / Real.sqrt N * (2 * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 12 := by field_simp; ring
  have h4 : 9 * Real.sqrt N * (1 - 1 / Real.sqrt N) = 9 * Real.sqrt N - 9 := by
    field_simp
  -- `9√N + 3 ≤ (45/4)√N` as `√N ≥ √2 > 4/3`.
  have h5 : (4 : ℝ) / 3 ≤ Real.sqrt N := by
    rw [show (4 : ℝ) / 3 = Real.sqrt ((4 / 3) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith

end

end QCertBench.MINFIND
