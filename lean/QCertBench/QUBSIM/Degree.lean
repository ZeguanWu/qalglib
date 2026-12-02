import QCertBench.QUBSIM.Statement
import QCertBench.JACOBIANGER.Tail

/-!
# QUBSIM: Eq. (1) and Eqs. (32)–(34)

* `qSpec`, `qBound`: the claims `QSpec`, `QBound` (`ITEM.md`, D4).
* `norm_sub_lcTrunc_le`: the tail bound for `|t| ≤ q + 1`, every real `t`, on the angle `θ`, which
  extends item `JACOBIANGER`'s LC (17) (`0 ≤ τ ≤ q − 1`).
* `abs_le_succ_of_tailBound`: `ε < 4` gives `|t| ≤ Q + 1` (`ITEM.md`, D3).
* `truncation`: the claim `Truncation`, from `T_k(sin θ)` (Eq. (30)).
-/

namespace QCertBench.QUBSIM

open Real JACOBIANGER Polynomial.Chebyshev
open scoped Nat

noncomputable section

lemma tailBound_eq (t : ℝ) (q : ℕ) : tailBound t q = 4 * (|t / 2| ^ q / q !) := by
  rw [tailBound, abs_div, abs_two, div_pow]
  ring

lemma exists_tailBound_le (t : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ q : ℕ, 1 ≤ q ∧ tailBound t q ≤ ε := by
  have h := FloorSemiring.tendsto_pow_div_factorial_atTop (|t / 2|)
  have h1 := h.eventually_lt_const (show (0 : ℝ) < ε / 4 by positivity)
  obtain ⟨q, hq, hq1⟩ := (h1.and (Filter.eventually_ge_atTop 1)).exists
  exact ⟨q, hq1, by rw [tailBound_eq]; linarith⟩

theorem qSpec : QSpec := by
  intro t ε hε
  have hne : {q : ℕ | 1 ≤ q ∧ tailBound t q ≤ ε}.Nonempty := exists_tailBound_le t hε
  have hm := Nat.sInf_mem hne
  exact ⟨hm.1, hm.2, fun q h1 h2 => Nat.sInf_le ⟨h1, h2⟩⟩

lemma tailBound_le_stirling (t : ℝ) (q : ℕ) (hq : 1 ≤ q) :
    tailBound t q ≤ 4 * (exp 1 * |t| / (2 * q)) ^ q := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 := pow_div_factorial_le_stirling (|t / 2|) (abs_nonneg _) q hq
  have hs1 : 1 ≤ √(2 * π * q) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [pi_gt_three]
  have hX : 0 ≤ (exp 1 * |t / 2| / q) ^ q := by positivity
  have h2 : (exp 1 * |t / 2| / q) ^ q / √(2 * π * q) ≤ (exp 1 * |t / 2| / q) ^ q :=
    div_le_self hX hs1
  have e : exp 1 * |t / 2| / q = exp 1 * |t| / (2 * q) := by
    rw [abs_div, abs_two]
    ring
  rw [e] at h1 h2
  rw [tailBound_eq]
  linarith

/-- `Q ≤ 3|t| + 2 log(1/ε) + 4` for `0 < ε < 1`. -/
lemma degreeQ_le {t ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (degreeQ t ε : ℝ) ≤ 3 * |t| + 2 * Real.log (1 / ε) + 4 := by
  set L := Real.log (1 / ε) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hlogε : Real.log ε = -L := by
    rw [hL, one_div, Real.log_inv, neg_neg]
  set r : ℝ := 3 * |t| + 2 * L + 3 with hr
  have hr0 : 0 ≤ r := by positivity
  set q : ℕ := ⌈r⌉₊ with hq
  have hqr : r ≤ q := Nat.le_ceil r
  have hq1 : 1 ≤ q := by
    have : (1 : ℝ) ≤ q := by rw [hr] at hqr; nlinarith [abs_nonneg t]
    exact_mod_cast this
  have hq0 : (0 : ℝ) < q := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    linarith
  have hbase : exp 1 * |t| / (2 * q) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have h4 : exp 1 * |t| ≤ 3 * |t| := mul_le_mul_of_nonneg_right h3 (abs_nonneg t)
    have h5 : 3 * |t| ≤ q := by rw [hr] at hqr; linarith
    linarith
  have hb0 : 0 ≤ exp 1 * |t| / (2 * q) := by positivity
  have h6 : 4 * (exp 1 * |t| / (2 * q)) ^ q ≤ 4 * (1 / 2 : ℝ) ^ q := by gcongr
  have h7 : 4 * (1 / 2 : ℝ) ^ q ≤ ε := by
    rw [← Real.log_le_log_iff (by positivity) hε, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, hlogε, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, one_div, Real.log_inv]
    have hl2 : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hqr' : 2 * L + 3 ≤ q := by rw [hr] at hqr; linarith [abs_nonneg t]
    have h8 : (2 * L + 1) * Real.log 2 ≤ ((q : ℝ) - 2) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h9 : L ≤ (2 * L + 1) * Real.log 2 := by nlinarith
    push_cast
    nlinarith
  have hle : degreeQ t ε ≤ q := (qSpec t ε hε).2.2 q hq1 ((tailBound_le_stirling t q hq1).trans
    (h6.trans h7))
  have hq2 : (q : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0
  have : (degreeQ t ε : ℝ) ≤ q := by exact_mod_cast hle
  rw [hr] at hq2
  linarith

theorem qBound : QBound := by
  refine ⟨⟨4, by norm_num, fun t ε hε hε1 => ?_⟩, tailBound_le_stirling⟩
  have h := degreeQ_le (t := t) hε hε1
  have hL0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  nlinarith [abs_nonneg t]

/-! ## The tail -/

/-- **Eq. (33) on the angle**: for `|t| ≤ q + 1`, the truncation is within `4|t|^q/(2^q q!)` of
`e^{−it sin θ}`. -/
lemma norm_sub_lcTrunc_le {t : ℝ} {q : ℕ} (ht : |t| ≤ q + 1) (θ : ℝ) :
    ‖Complex.exp (-(Complex.I * ((t * sin θ : ℝ) : ℂ))) - lcTrunc t q θ‖ ≤ tailBound t q := by
  set x : ℝ := |t / 2| ^ q / q ! with hx
  have htail := (hasSum_nat_add_iff' q).mpr (hasSum_lcTerm t θ)
  have hgeo : HasSum (fun k : ℕ => 2 * (x * (1 / 2 : ℝ) ^ k)) (4 * x) := by
    have := ((hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      x).mul_left 2
    convert this using 1
    norm_num
    ring
  rw [lcTrunc_eq, tailBound_eq]
  refine htail.norm_le_of_bounded hgeo fun k => ?_
  rw [add_comm k q]
  refine (norm_lcTerm_le t θ (q + k)).trans ?_
  have h : |J (q + k) t| ≤ x * (1 / 2) ^ k := (eq55 (q + k) t).trans
    (pow_div_factorial_add_le' (|t / 2|) (1 / 2) (abs_nonneg _) q k (by
      rw [abs_div, abs_two]
      linarith))
  linarith

/-- `q! 2^q ≤ (q + 1)^q`. -/
lemma factorial_mul_two_pow_le (q : ℕ) : q ! * 2 ^ q ≤ (q + 1) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : 2 * (q + 1) ^ (q + 1) ≤ (q + 1 + 1) ^ (q + 1) := by
      have h2 : ((q + 1 : ℕ) : ℝ) ^ (q + 1) * 2 ≤ ((q + 1 + 1 : ℕ) : ℝ) ^ (q + 1) := by
        have h3 : (1 : ℝ) + ((q + 1 : ℕ) : ℝ) * (1 / ((q + 1 : ℕ) : ℝ)) ≤
            (1 + 1 / ((q + 1 : ℕ) : ℝ)) ^ (q + 1) :=
          one_add_mul_le_pow (by have : (0 : ℝ) ≤ 1 / ((q + 1 : ℕ) : ℝ) := by positivity
                                 linarith) (q + 1)
        have hp : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
        rw [mul_one_div_cancel hp.ne'] at h3
        have e : ((q + 1 + 1 : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) * (1 + 1 / ((q + 1 : ℕ) : ℝ)) := by
          field_simp
          push_cast
          ring
        rw [e, mul_pow]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have : (((2 * (q + 1) ^ (q + 1) : ℕ)) : ℝ) ≤ (((q + 1 + 1) ^ (q + 1) : ℕ) : ℝ) := by
        push_cast at h2 ⊢
        linarith
      exact_mod_cast this
    calc (q + 1)! * 2 ^ (q + 1) = (q + 1) * 2 * (q ! * 2 ^ q) := by
          rw [Nat.factorial_succ, pow_succ]
          ring
      _ ≤ (q + 1) * 2 * (q + 1) ^ q := Nat.mul_le_mul_left _ ih
      _ = 2 * (q + 1) ^ (q + 1) := by rw [pow_succ]; ring
      _ ≤ _ := h1

/-- **D3**: if `|t| > q + 1`, then `4|t|^q/(2^q q!) ≥ 4`; so a bound below `4` forces
`|t| ≤ q + 1`. -/
lemma abs_le_succ_of_tailBound {t : ℝ} {q : ℕ} (h : tailBound t q < 4) : |t| ≤ q + 1 := by
  by_contra hlt
  push Not at hlt
  have h1 : ((q + 1 : ℕ) : ℝ) ^ q ≤ |t| ^ q := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    exact hlt.le
  have h2 : (((q ! * 2 ^ q : ℕ)) : ℝ) ≤ ((q + 1) ^ q : ℕ) := by
    exact_mod_cast factorial_mul_two_pow_le q
  push_cast at h1 h2
  have hpos : (0 : ℝ) < 2 ^ q * q ! := by positivity
  rw [tailBound, div_lt_iff₀ hpos] at h
  nlinarith

/-! ## Eq. (30): `T_k(sin θ)` -/

lemma T_sin (k : ℕ) (θ : ℝ) :
    (T ℝ (k : ℤ)).eval (sin θ) = cos (k * (π / 2 - θ)) := by
  rw [← cos_pi_div_two_sub θ, T_real_cos]
  norm_cast

lemma T_sin_even {k : ℕ} (hk : Even k) (θ : ℝ) :
    (T ℝ (k : ℤ)).eval (sin θ) = (-1) ^ (k / 2) * cos (k * θ) := by
  obtain ⟨m, rfl⟩ := hk
  have h2 : (m + m) / 2 = m := by omega
  rw [T_sin, h2, ← Real.cos_nat_mul_pi_sub]
  congr 1
  push_cast
  ring

lemma T_sin_odd {k : ℕ} (hk : Odd k) (θ : ℝ) :
    (T ℝ (k : ℤ)).eval (sin θ) = (-1) ^ ((k - 1) / 2) * sin (k * θ) := by
  obtain ⟨m, rfl⟩ := hk
  have h2 : (2 * m + 1 - 1) / 2 = m := by omega
  rw [T_sin, h2, ← Real.cos_pi_div_two_sub ((2 * m + 1 : ℕ) * θ), ← Real.cos_add_nat_mul_pi]
  congr 1
  push_cast
  ring

lemma neg_one_pow_mul_self (m : ℕ) : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by
  rw [← mul_pow]
  simp

/-- **Eq. (30)**: at `λ = sin θ`, Eq. (34) is the truncation on the angle. -/
lemma tilde_sin (t θ : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ((aTilde t q (sin θ) : ℝ) : ℂ) + Complex.I * ((cTilde t q (sin θ) : ℝ) : ℂ) =
      lcTrunc t q θ := by
  induction q, hq using Nat.le_induction with
  | base =>
    have h1 : aTilde t 1 (sin θ) = J 0 t := by simp [aTilde]
    have h2 : cTilde t 1 (sin θ) = 0 := by
      simp [cTilde, Finset.range_one, Finset.filter_singleton]
    rw [h1, h2]
    simp [lcTrunc]
  | succ q hq ih =>
    have hq0 : q ≠ 0 := by omega
    have ha : aTilde t (q + 1) (sin θ) = aTilde t q (sin θ) +
        if Even q then 2 * J q t * cos (q * θ) else 0 := by
      simp only [aTilde, Finset.sum_filter]
      rw [Finset.sum_Ico_succ_top hq]
      split_ifs with h
      · have := T_sin_even h θ
        have e : (T ℝ (q : ℤ)).eval (sin θ) = (-1) ^ (q / 2) * cos (q * θ) := this
        rw [e]
        have := neg_one_pow_mul_self (q / 2)
        linear_combination (2 * J q t * cos (q * θ)) * this
      · ring
    have hc : cTilde t (q + 1) (sin θ) = cTilde t q (sin θ) +
        if Odd q then -(2 * J q t * sin (q * θ)) else 0 := by
      simp only [cTilde, Finset.sum_filter]
      rw [Finset.sum_range_succ]
      split_ifs with h
      · have := T_sin_odd h θ
        have e : (T ℝ (q : ℤ)).eval (sin θ) = (-1) ^ ((q - 1) / 2) * sin (q * θ) := this
        rw [e]
        have := neg_one_pow_mul_self ((q - 1) / 2)
        linear_combination (-2 * J q t * sin (q * θ)) * this
      · ring
    have hl : lcTrunc t (q + 1) θ = lcTrunc t q θ + lcTerm t θ q := by
      rw [lcTrunc_eq, lcTrunc_eq, Finset.sum_range_succ]
    rw [hl, ← ih, ha, hc, lcTerm, ite_eq_right hq0]
    by_cases he : Even q
    · have hno : ¬ Odd q := Nat.not_odd_iff_even.mpr he
      simp only [he, hno, ite_true, ite_false]
      push_cast
      ring
    · have ho : Odd q := Nat.not_even_iff_odd.mp he
      simp only [he, ho, ite_true, ite_false]
      push_cast
      ring

/-- **Eqs. (32)–(34)**, the claim `Truncation`. -/
theorem truncation : Truncation := by
  intro t q hq ht l hl
  have hs : sin (arcsin l) = l := Real.sin_arcsin hl.1 hl.2
  have h := norm_sub_lcTrunc_le ht (arcsin l)
  rw [← tilde_sin t (arcsin l) hq, hs, norm_sub_rev, mul_comm t l] at h
  exact h

end

end QCertBench.QUBSIM
