import QCertBench.JACOBIANGER.Main

/-!
# JACOBIANGER: sanity checks

The hypotheses of every claim in `QCertBench.JACOBIANGER.Statement` can hold together, over the
whole parameter range the sources cover, and the objects the statement uses are not degenerate.
After the proof: `J` is the standard series (`J_series`), `r` takes a known value
(`r_one_quarter`), and the multiplicative form of the block's `O(r(|t|, ε))` fails for GSLW's odd
truncations (`block_odd_multiplicative_fails`, issue JA-4).
-/

namespace QCertBench.JACOBIANGER.Sanity

open Real Polynomial Polynomial.Chebyshev
open scoped Nat

/-- `J` is not degenerate: `J₀(0) = 1` and `J_m(0) = 0` for `m ≥ 1` (Mathlib's
`Complex.besselJ_zero`). -/
theorem J_zero (m : ℕ) : J m 0 = if m = 0 then 1 else 0 := by
  unfold J
  rw [Complex.ofReal_zero, Complex.besselJ_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    simp [this, hm.ne']

/-- `1/4 < 1/e`, so `ε = 1/4` is allowed in Lemma 57 and in the block's claim. -/
theorem quarter_lt_inv_e : (1 / 4 : ℝ) < 1 / exp 1 := by
  have h := Real.exp_one_lt_d9
  rw [one_div_lt_one_div (by norm_num) (exp_pos 1)]
  linarith

/-- The hypotheses of `Lemma57` and `BlockTruncation` hold together: `t = 1`, `ε = 1/4`; and for
every `t ≠ 0`, every `ε ∈ (0, 1/e)` is allowed. -/
theorem lemma57_hyps : (1 : ℝ) ≠ 0 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / exp 1 :=
  ⟨one_ne_zero, by norm_num, quarter_lt_inv_e⟩

/-- In Lemma 57, `5ε/4 ∈ (0, 1)` for every `ε ∈ (0, 1/e)`, so `r(e|t|/2, 5ε/4)` is in the range
of (52) for every `t ≠ 0`. -/
theorem lemma57_r_args (t ε : ℝ) (ht : t ≠ 0) (hε : 0 < ε) (hε' : ε < 1 / exp 1) :
    0 < exp 1 * |t| / 2 ∧ 0 < 5 / 4 * ε ∧ 5 / 4 * ε < 1 := by
  refine ⟨by positivity, by positivity, ?_⟩
  have h := Real.exp_one_gt_d9
  have h1 : 1 / exp 1 < 1 / 2 := by
    rw [one_div_lt_one_div (exp_pos 1) (by norm_num)]; linarith
  linarith

/-- The hypotheses of `Def52` and of both cases of `Lemma59` hold: `t = 1 ≥ ln 2/e` with
`ε = 1/2`, and `t = 1/100 ≤ ln 2/e` with `ε = 1/2`; and `q = 1 > 0`. -/
theorem lemma59_hyps :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ log (1 / (1 / 2)) / exp 1 ≤ (1 : ℝ) ∧
      (1 / 100 : ℝ) ≤ log (1 / (1 / 2)) / exp 1 := by
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  have hl : log (1 / (1 / 2) : ℝ) = log 2 := by norm_num
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [hl, div_le_one (exp_pos 1)]; linarith
  · rw [hl, le_div_iff₀ (exp_pos 1)]; nlinarith

/-- The hypotheses of `Eq56` hold with `q ≥ |t| − 1` attained: `q = 1`, `t = 2`. -/
theorem eq56_hyps : 1 ≤ (1 : ℕ) ∧ |(2 : ℝ)| - 1 ≤ ((1 : ℕ) : ℝ) := by
  refine ⟨le_rfl, ?_⟩
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num

/-- The hypotheses of `LC17` hold with `τ = q − 1 > 0` attained: `q = 3`, `τ = 2`. -/
theorem lc17_hyps : 1 ≤ (3 : ℕ) ∧ (0 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ ((3 : ℕ) : ℝ) - 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  norm_num

/-- `J` is Bessel's series: `J_m(t) = ∑_k (−1)^k (t/2)^{m+2k} / (k! (m+k)!)`. -/
theorem J_series (m : ℕ) (t : ℝ) :
    HasSum (fun k : ℕ => (-1) ^ k * (t / 2) ^ (m + 2 * k) / ((k ! : ℝ) * ((m + k) ! : ℝ))) (J m t) :=
  J_hasSum m t

/-- A value of `r`: `(1/2)^2 = 1/4`, so `r(1, 1/4) = 2`. -/
theorem r_one_quarter : r 1 (1 / 4) = 2 := by
  obtain ⟨h1, h2⟩ := r_spec (t := 1) (ε := 1 / 4) one_pos (by norm_num) (by norm_num)
  have h2' : ((1 : ℝ) / 2) ^ (2 : ℝ) = 1 / 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  exact (strictAntiOn_rpow one_pos).injOn (Set.mem_Ici.mpr h1.le) (Set.mem_Ici.mpr (by norm_num))
    (h2.trans h2'.symm)

/-- `J₁(t) > 0` for `0 < t ≤ 1`: `J₀ ≥ cos 1` on `[0, 1]` by Bessel's integral, and
`t J₁(t) = ∫_0^t s J₀(s) ds`. -/
theorem J_one_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : 0 < J 1 t := by
  have hc1 : 0 < cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by
    linarith [pi_gt_three]⟩
  have hJ0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, cos 1 ≤ J 0 s := by
    intro s hs
    have hint : ∫ θ in (0 : ℝ)..π, cos 1 ≤ ∫ θ in (0 : ℝ)..π, cos (s * cos θ) := by
      refine intervalIntegral.integral_mono_on pi_pos.le intervalIntegrable_const
        ((by fun_prop : Continuous fun θ : ℝ => cos (s * cos θ)).intervalIntegrable 0 π)
        fun θ _ => ?_
      rw [← Real.cos_abs (s * cos θ)]
      have hb : |s * cos θ| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hs.1]
        calc s * |cos θ| ≤ 1 * 1 := mul_le_mul hs.2 (abs_cos_le_one θ) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_gt_three]) hb
    rw [← pi_mul_J_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    nlinarith [pi_pos]
  have hI := integral_pow_mul_J 0 t
  have hmono : ∫ s in (0 : ℝ)..t, s * cos 1 ≤ ∫ s in (0 : ℝ)..t, s ^ (0 + 1) * J 0 s := by
    refine intervalIntegral.integral_mono_on ht0.le
      ((by fun_prop : Continuous fun s : ℝ => s * cos 1).intervalIntegrable 0 t)
      (((continuous_id.pow _).mul (continuous_J 0)).intervalIntegrable 0 t) fun s hs => ?_
    rw [zero_add, pow_one]
    exact mul_le_mul_of_nonneg_left (hJ0 s ⟨hs.1, hs.2.trans ht1⟩) hs.1
  rw [hI, intervalIntegral.integral_mul_const, integral_id] at hmono
  simp only [zero_add, pow_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at hmono
  have h1 : 0 < t ^ 2 / 2 * cos 1 := by positivity
  have h2 : 0 < t * J 1 t := by linarith
  exact pos_of_mul_pos_right h2 ht0.le

/-- Issue JA-4: no constant `C` gives degree `≤ C r(|t|, ε)` for GSLW's odd truncations (Lemma 57's
`R`): at `ε = 1/4` and small `t > 0`, `R = 0`, the odd truncation `2 J₁(t) T₁` has degree `1`, while
`r(t, 1/4) → 0`. So `BlockTruncation` states `C r(|t|, ε) + 1` for the odd truncation. -/
theorem block_odd_multiplicative_fails :
    ¬ ∃ K : ℝ, ∀ t : ℝ, t ≠ 0 → ∀ ε : ℝ, 0 < ε → ε < 1 / exp 1 →
      ((sinPoly t (R57 t ε)).natDegree : ℝ) ≤ K * r |t| ε := by
  rintro ⟨K, hK⟩
  have he := Real.exp_one_gt_d9
  set C' := max K 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  set L := log (1 / (1 / 4 : ℝ)) with hL
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hL4 : L ≤ 4 / exp 1 := by
    rw [hL, show (1 : ℝ) / (1 / 4) = 4 by norm_num]; exact log_le_div_e (by norm_num)
  set t := L / exp (4 * C' * L + 1) with ht
  have ht0 : 0 < t := by positivity
  have hexp : exp 1 ≤ exp (4 * C' * L + 1) := Real.exp_le_exp.mpr (by nlinarith)
  have htL : t ≤ L / exp 1 := div_le_div_of_nonneg_left hL0.le (exp_pos 1) hexp
  have ht1 : t ≤ 1 := by
    refine htL.trans ?_
    rw [div_le_one (exp_pos 1)]
    refine hL4.trans ?_
    rw [div_le_iff₀ (exp_pos 1)]; nlinarith
  -- `r(t, 1/4) < 1/C'`
  have hr : r t (1 / 4) < 1 / C' := by
    have h60 := (lemma59.2.1 t (1 / 4) ht0 (by norm_num) (by norm_num) htL).2
    have hLt : L / t = exp (4 * C' * L + 1) := by rw [ht]; field_simp
    rw [← hL, hLt] at h60
    have hlog : 4 * C' * L + 1 < log (exp 1 + exp (4 * C' * L + 1)) := by
      have := Real.log_lt_log (exp_pos (4 * C' * L + 1))
        (show exp (4 * C' * L + 1) < exp 1 + exp (4 * C' * L + 1) by linarith [exp_pos 1])
      rwa [Real.log_exp] at this
    have hpos : 0 < 4 * C' * L := by positivity
    calc r t (1 / 4) ≤ 4 * L / log (exp 1 + exp (4 * C' * L + 1)) := h60
      _ < 4 * L / (4 * C' * L) := div_lt_div_of_pos_left (by positivity) hpos (by linarith)
      _ = 1 / C' := by field_simp
  -- `R = 0`
  have hR0 : R57 t (1 / 4) = 0 := by
    rw [R57, abs_of_pos ht0, Nat.floor_eq_zero]
    have h1 : r (exp 1 * t / 2) (5 / 4 * (1 / 4)) ≤ r (exp 1 * t / 2) (1 / 4) :=
      r_anti (by positivity) (by norm_num) (by norm_num) (by norm_num)
    have h2 : r (exp 1 / 2 * t) (1 / 4) ≤ exp 1 / 2 * r t (1 / 4) :=
      r_mul_le ht0 (by norm_num) (by norm_num) (by linarith)
    rw [show exp 1 / 2 * t = exp 1 * t / 2 by ring] at h2
    have h3 : exp 1 / 2 * r t (1 / 4) < exp 1 / 2 * (1 / C') :=
      mul_lt_mul_of_pos_left hr (by positivity)
    have h4 : 1 / C' ≤ 1 := by rw [div_le_one (by linarith)]; exact hC'1
    have he' := Real.exp_one_lt_d9
    nlinarith
  -- the odd truncation is `2 J₁(t) X`, of degree `1`
  have hpoly : sinPoly t 0 = Polynomial.C (2 * J 1 t) * X := by
    simp only [sinPoly, zero_add, Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero,
      Nat.cast_one, T_one, Polynomial.C_mul, map_ofNat, map_one, one_mul]
    ring
  have hdeg : (sinPoly t 0).natDegree = 1 := by
    rw [hpoly]; exact natDegree_C_mul_X _ (by have := J_one_pos ht0 ht1; positivity)
  have hq : (1 / 4 : ℝ) < 1 / exp 1 := quarter_lt_inv_e
  have := hK t ht0.ne' (1 / 4) (by norm_num) hq
  rw [hR0, hdeg, abs_of_pos ht0, Nat.cast_one] at this
  have hrpos : 0 < r t (1 / 4) := ht0.trans (r_spec ht0 (by norm_num) (by norm_num)).1
  have h5 : K * r t (1 / 4) ≤ C' * r t (1 / 4) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hrpos.le
  have h6 : C' * r t (1 / 4) < C' * (1 / C') := mul_lt_mul_of_pos_left hr (by linarith)
  rw [mul_one_div_cancel (by linarith)] at h6
  linarith

/-- `R = 1` in Lemma 57 at `t = 1`, `ε = 1/8`: `2 ≤ r(e/2, 5/32) < 4`, since `(e/4)² ≥ 5/32 > (e/8)⁴`. -/
theorem R57_one_eighth : R57 1 (1 / 8) = 1 := by
  have he := Real.exp_one_gt_d9
  have he' := Real.exp_one_lt_d9
  have ht' : (0 : ℝ) < exp 1 * |1| / 2 := by positivity
  have hρ2 : 2 ≤ r (exp 1 * |1| / 2) (5 / 4 * (1 / 8)) := by
    refine le_r ht' (by norm_num) (by norm_num) (by rw [abs_one]; linarith) ?_
    rw [abs_one, show exp 1 * 1 / 2 / 2 = exp 1 / 4 by ring, Real.rpow_two]
    nlinarith
  have hρ4 : r (exp 1 * |1| / 2) (5 / 4 * (1 / 8)) < 4 := by
    refine r_lt ht' (by norm_num) (by norm_num) (by rw [abs_one]; linarith) ?_
    have e4 : (exp 1 / 8) ^ (4 : ℝ) = (exp 1 / 8) ^ 4 := by rw [← Real.rpow_natCast]; norm_num
    rw [abs_one, show exp 1 * 1 / 2 / 4 = exp 1 / 8 by ring, e4]
    have h1 : exp 1 / 8 ≤ 3 / 8 := by linarith
    have h0 : 0 ≤ exp 1 / 8 := by positivity
    calc (exp 1 / 8) ^ 4 ≤ (3 / 8) ^ 4 := pow_le_pow_left₀ h0 h1 4
      _ < 5 / 4 * (1 / 8) := by norm_num
  rw [R57, Nat.floor_eq_iff (by linarith)]
  push_cast
  constructor <;> linarith

/-- `J₂(1) > 1/16`: the series term `k = 0` is `1/8`, the rest is at most `∑_{k ≥ 1} (1/8)(1/4)^k = 1/24`. -/
theorem J_two_one_gt : 1 / 16 < J 2 1 := by
  have h := (hasSum_nat_add_iff' 1).mpr (J_hasSum 2 1)
  simp only [Finset.range_one, Finset.sum_singleton] at h
  have hg : HasSum (fun k : ℕ => (1 / 8 : ℝ) * (1 / 4) ^ (k + 1)) (1 / 24) := by
    have := ((hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      ((1 / 8 : ℝ) * (1 / 4)))
    convert this using 1
    · funext k; ring
    · norm_num
  have hb := h.norm_le_of_bounded hg fun k => by
    refine (abs_J_term_le 2 (k + 1) 1).trans ?_
    rw [abs_one]
    have hk : (1 : ℝ) ≤ ((k + 1) ! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k + 1) := by positivity
    calc (1 / 2 : ℝ) ^ 2 / (2 ! : ℕ) * ((((1 : ℝ) / 2) ^ 2) ^ (k + 1) / ((k + 1) ! : ℕ))
        = 1 / 8 * ((1 / 4) ^ (k + 1) / ((k + 1) ! : ℝ)) := by norm_num
      _ ≤ 1 / 8 * (1 / 4) ^ (k + 1) := by
        gcongr; exact div_le_self hp hk
  rw [Real.norm_eq_abs] at hb
  norm_num at hb
  have := (abs_le.mp hb).1
  linarith

/-- Issue JA-9: GSLW print Lemma 57's cosine error as `‖cos(tx) − J₀(t) + 2∑_{k=1}^R (−1)^k J_{2k}(t)
T_{2k}(x)‖ ≤ ε`, without parentheses (p. 49, and the left side of (53), p. 50). Read literally it is
false: at `t = 1`, `ε = 1/8`, `x = 0` (so `R = 1`), the printed expression is
`1 − J₀(1) + 2J₂(1)`, while Lemma 57 (as stated, with the sum subtracted) gives
`|1 − J₀(1) − 2J₂(1)| ≤ 1/8`, and `J₂(1) > 1/16`. `Lemma57` states the error with the whole
truncation subtracted, which the expansion and GSLW's proof support. -/
theorem lemma57_printed_sign_false :
    ¬ ∀ t : ℝ, t ≠ 0 → ∀ ε : ℝ, 0 < ε → ε < 1 / exp 1 → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |cos (t * x) - J 0 t + 2 * ∑ k ∈ Finset.Icc 1 (R57 t ε),
        (-1) ^ k * J (2 * k) t * (T ℝ (2 * k : ℕ)).eval x| ≤ ε := by
  intro h
  have he := Real.exp_one_gt_d9
  have he' := Real.exp_one_lt_d9
  have hε : (1 / 8 : ℝ) < 1 / exp 1 := by
    rw [one_div_lt_one_div (by norm_num) (exp_pos 1)]; linarith
  have hx : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h2 := h 1 one_ne_zero (1 / 8) (by norm_num) hε 0 hx
  obtain ⟨-, -, herr⟩ := lemma57 1 one_ne_zero (1 / 8) (by norm_num) hε
  have h1 := (herr 0 hx).1
  rw [R57_one_eighth] at h1 h2
  rw [eval_cosPoly] at h1
  have hT : (T ℝ ((2 * 1 : ℕ) : ℤ)).eval (0 : ℝ) = -1 := by
    rw [show ((2 * 1 : ℕ) : ℤ) = 2 by norm_num, T_two]; simp
  simp only [Finset.Icc_self, Finset.sum_singleton, Finset.range_one, mul_zero, cos_zero, hT] at h1 h2
  have hJ := J_two_one_gt
  norm_num at h1 h2
  have a1 := (abs_le.mp h1).1
  have a2 := (abs_le.mp h2).2
  linarith

end QCertBench.JACOBIANGER.Sanity
