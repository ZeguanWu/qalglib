import QCertBench.SSOSIM.Counts
import QCertBench.SSOTIME.Main

/-!
# SSOSIM: the parameters and the explicit `Õ` bounds (proof module)

Issue SSO-23 (local derivations): `r_j ≥ 1` and `2^5 (d + 1)/16 · τ_j ≤ r_j ln 2`; `R ≤ 2(d + 1)∑_j τ_j/ln 2 + q`;
`∑_j τ_j = 2T₂` (item SSOQLSP's expected time, item SSOTIME's `T₂`) and `T₂ ≤ 400κ log(12κ)/ε` (SSOTIME's main
bound at `ε/2`); `q ≤ 18 log²(12κ)/ε` (SSOTIME's step size at `ε/2`); `K ≤ C_K log(2R/ε)` (TAYLORSIM's
`OrderBound`, `numSeg (R ln 2) = R`); hence `KR ≤ 39696 C_K (dκ/ε) log²(12dκ/ε)`.
-/

namespace QCertBench.SSOSIM

open Real QCertBench.CIRCUIT

noncomputable section

variable {d : ℕ} {κ ε : ℝ}

lemma tau_pos (hκ : 1 ≤ κ) (j : ℕ) : 0 < tau κ ε j :=
  div_pos (by positivity) (Real.sqrt_pos.2 (SSOTIME.gapStar_pos hκ _))

lemma one_le_segs (hκ : 1 ≤ κ) (j : ℕ) : 1 ≤ segs d κ ε j := by
  have h1 := tau_pos (ε := ε) hκ j
  have h2 := TAYLORSIM.log_two_pos'
  exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'

/-- `2^5 · (d + 1)/16 · τ_j ≤ r_j ln 2`: the segments cover the largest time (TAYLORGATES's `SegError`). -/
lemma cover (j : ℕ) : (2 : ℝ) ^ 5 * weight d * tau κ ε j ≤ segs d κ ε j * Real.log 2 := by
  have h2 := TAYLORSIM.log_two_pos'
  calc (2 : ℝ) ^ 5 * weight d * tau κ ε j = 2 * ((d : ℝ) + 1) * tau κ ε j / Real.log 2 * Real.log 2 := by
        unfold weight; field_simp; ring
    _ ≤ segs d κ ε j * Real.log 2 := mul_le_mul_of_nonneg_right (Nat.le_ceil _) h2.le

lemma segs_le (hκ : 1 ≤ κ) (j : ℕ) :
    (segs d κ ε j : ℝ) ≤ 2 * ((d : ℝ) + 1) * tau κ ε j / Real.log 2 + 1 := by
  have h1 := tau_pos (ε := ε) hκ j
  have h2 := TAYLORSIM.log_two_pos'
  exact (Nat.ceil_lt_add_one (by positivity)).le

lemma sum_tau_nonneg (hκ : 1 ≤ κ) : 0 ≤ ∑ j ∈ Finset.Icc 1 (steps κ ε), tau κ ε j :=
  Finset.sum_nonneg fun j _ => (tau_pos hκ j).le

/-- **`R ≤ 2(d + 1)∑_j τ_j/ln 2 + q`.** -/
theorem totalSegs_le (hκ : 1 ≤ κ) :
    (totalSegs d κ ε : ℝ) ≤
      2 * ((d : ℝ) + 1) * (∑ j ∈ Finset.Icc 1 (steps κ ε), tau κ ε j) / Real.log 2 + steps κ ε := by
  unfold totalSegs
  push_cast
  calc ∑ j ∈ Finset.Icc 1 (steps κ ε), (segs d κ ε j : ℝ)
      ≤ ∑ j ∈ Finset.Icc 1 (steps κ ε), (2 * ((d : ℝ) + 1) * tau κ ε j / Real.log 2 + 1) :=
        Finset.sum_le_sum fun j _ => segs_le hκ j
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
        simp

lemma le_totalSegs (hκ : 1 ≤ κ) : (steps κ ε : ℝ) ≤ totalSegs d κ ε := by
  unfold totalSegs
  have : ∑ j ∈ Finset.Icc 1 (steps κ ε), (1 : ℕ) ≤ ∑ j ∈ Finset.Icc 1 (steps κ ε), segs d κ ε j :=
    Finset.sum_le_sum fun j _ => one_le_segs hκ j
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one, Nat.add_sub_cancel] at this
  exact_mod_cast this

/-- **`∑_j τ_j = 2T₂`**, with `T₂` the expected total time of item SSOQLSP's `alg2 κ (ε/2)`. -/
theorem sum_tau_eq (hκ : 1 ≤ κ) {n : ℕ} (A : Op n) (b : State n) :
    ∑ j ∈ Finset.Icc 1 (steps κ ε), tau κ ε j = 2 * (SSOQLSP.alg2 κ (ε / 2) A b).expectedTime := by
  rw [SSOQLSP.RMProg.expectedTime_eq _ (fun j _ => tau_pos hκ j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show tau κ ε j = 2 * (tau κ ε j / 2)
  ring

/-- **`∑_j τ_j ≤ 800κ log(12κ)/ε`** (item SSOTIME at `ε/2`). -/
theorem sum_tau_le (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∑ j ∈ Finset.Icc 1 (steps κ ε), tau κ ε j ≤ 800 * κ * Real.log (12 * κ) / ε := by
  have hT := SSOTIME.statement
  obtain ⟨-, hgrid, -, hT2⟩ := hT.2.2.2.2.2.2.2.2 κ (ε / 2) hκ (by linarith) (by linarith)
  have hsum := (hT.2.1 κ (steps κ ε) hκ).2.2.2.2.2.2.2.2.2.2.2
  have e : ∀ j, tau κ ε j = SSOTIME.tau2 κ (steps κ ε) j := fun j => by
    unfold tau SSOTIME.tau2 sPt steps
    rw [hgrid j]
  rw [Finset.sum_congr rfl fun j _ => e j, hsum]
  calc 2 * SSOTIME.T2 κ (steps κ ε) ≤ 2 * (200 * κ * Real.log (12 * κ) / (ε / 2)) := by
        unfold steps; linarith
    _ = 800 * κ * Real.log (12 * κ) / ε := by field_simp; ring

/-- **`q ≤ 18 log²(12κ)/ε` and `16 log²(12κ)/ε ≤ q`** (item SSOTIME at `ε/2`). -/
theorem steps_bounds (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    16 * Real.log (12 * κ) ^ 2 / ε ≤ steps κ ε ∧ (steps κ ε : ℝ) ≤ 18 * Real.log (12 * κ) ^ 2 / ε := by
  obtain ⟨h1, h2, -⟩ := SSOTIME.statement.2.2.2.2.2.2.2.1 κ (ε / 2) hκ (by linarith) (by linarith)
  refine ⟨le_of_eq_of_le ?_ h1, le_of_le_of_eq h2 ?_⟩ <;> field_simp <;> ring

/-! ## Elementary estimates -/

lemma exp_one_lt_three : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)

lemma two_le_log_twelve_mul (hκ : 1 ≤ κ) : 2 ≤ Real.log (12 * κ) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have := exp_one_lt_three
  have := Real.exp_pos 1
  nlinarith

lemma log_le_five_add (x : ℝ) (hx : 0 < x) : Real.log (92 * x) ≤ 5 + Real.log x := by
  rw [Real.log_mul (by norm_num) hx.ne']
  have : Real.log 92 ≤ 5 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    have := Real.exp_one_gt_d9
    rw [h]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) this.le 5]
  linarith

/-- **`K ≤ C_K log(2R/ε)`** from TAYLORSIM's `OrderBound`, when `R ≥ 64/ε`. -/
theorem order_le {CK : ℝ}
    (hCK : ∀ T ε' : ℝ, 0 < ε' → 0 < T → Real.exp 1 * ε' < TAYLORSIM.numSeg T →
      (TAYLORSIM.order T ε' : ℝ) ≤
        CK * (Real.log (TAYLORSIM.numSeg T / ε') / Real.log (Real.log (TAYLORSIM.numSeg T / ε'))))
    (hCK0 : 0 < CK) (hε0 : 0 < ε) (hε1 : ε < 1) (hR : 64 / ε ≤ totalSegs d κ ε) :
    (order d κ ε : ℝ) ≤ CK * Real.log (2 * totalSegs d κ ε / ε) := by
  set R : ℕ := totalSegs d κ ε with hRdef
  have hR64 : (64 : ℝ) ≤ R := le_trans (by rw [le_div_iff₀ hε0]; linarith) hR
  have hns : TAYLORSIM.numSeg (R * Real.log 2) = R := by
    unfold TAYLORSIM.numSeg
    rw [mul_div_cancel_right₀ _ TAYLORSIM.log_two_pos'.ne', Nat.ceil_natCast]
  have hY : (R : ℝ) / (ε / 2) = 2 * R / ε := by field_simp
  have h := hCK (R * Real.log 2) (ε / 2) (by linarith) (by
    have := TAYLORSIM.log_two_pos'; positivity) (by
      rw [hns]; have := exp_one_lt_three; nlinarith)
  rw [hns, hY] at h
  -- `log log (2R/ε) ≥ 1`
  have hY27 : (27 : ℝ) ≤ 2 * R / ε := by
    rw [le_div_iff₀ hε0]; nlinarith
  have hl3 : 3 ≤ Real.log (2 * R / ε) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have he3 := exp_one_lt_three
    nlinarith [pow_le_pow_left₀ (Real.exp_pos 1).le he3.le 3]
  have hll : 1 ≤ Real.log (Real.log (2 * R / ε)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := exp_one_lt_three
    linarith
  calc (order d κ ε : ℝ) ≤ CK * (Real.log (2 * R / ε) / Real.log (Real.log (2 * R / ε))) := h
    _ ≤ CK * Real.log (2 * R / ε) :=
        mul_le_mul_of_nonneg_left (div_le_self (by linarith) hll) hCK0.le

/-- **The final arithmetic** (issue SSO-23): from `R ≤ 2(d + 1)S/ln 2 + q`, `S ≤ 800κL/ε`, `q ≤ 18L²/ε`
(`L = log(12κ)`) and `K ≤ C_K log(2R/ε)`: `KR ≤ 39696 C_K (dκ/ε) log²(12dκ/ε)`. -/
theorem KR_le {R K S q CK : ℝ} (hd : 1 ≤ (d : ℝ)) (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hS0 : 0 ≤ S) (hS : S ≤ 800 * κ * Real.log (12 * κ) / ε) (hq : q ≤ 18 * Real.log (12 * κ) ^ 2 / ε)
    (hR : R ≤ 2 * ((d : ℝ) + 1) * S / Real.log 2 + q) (hR0 : 0 < R)
    (hK : K ≤ CK * Real.log (2 * R / ε)) (hCK : 0 < CK) :
    K * R ≤ 39696 * CK * ((d : ℝ) * κ / ε) * Real.log (12 * d * κ / ε) ^ 2 := by
  set L := Real.log (12 * κ) with hL
  set X := 12 * (d : ℝ) * κ / ε with hX
  set LX := Real.log X with hLX
  have hL2 : 2 ≤ L := two_le_log_twelve_mul hκ
  have hLle : L ≤ 12 * κ := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hX0 : 0 < X := by positivity
  have h12 : 12 * κ ≤ X := by
    rw [hX, le_div_iff₀ hε0]; nlinarith
  have hLLX : L ≤ LX := Real.log_le_log (by positivity) h12
  have hLX2 : 2 ≤ LX := hL2.trans hLLX
  have hLXX : LX ≤ X := (Real.log_le_sub_one_of_pos hX0).trans (by linarith)
  have hdk : (1 : ℝ) ≤ (d : ℝ) * κ := by nlinarith
  -- `R ≤ 6616 (dκ/ε) L`
  have hln : 1 / Real.log 2 ≤ 2 := by
    rw [div_le_iff₀ TAYLORSIM.log_two_pos']; have := TAYLORSIM.half_lt_log_two; linarith
  have hA : 2 * ((d : ℝ) + 1) * S / Real.log 2 ≤ 6400 * ((d : ℝ) * κ / ε) * L := by
    have e1 : 2 * ((d : ℝ) + 1) * S / Real.log 2 = 2 * ((d : ℝ) + 1) * S * (1 / Real.log 2) := by ring
    have hdS : 0 ≤ 2 * ((d : ℝ) + 1) * S := by positivity
    have e2 : 2 * ((d : ℝ) + 1) * S * (1 / Real.log 2) ≤ 2 * ((d : ℝ) + 1) * S * 2 :=
      mul_le_mul_of_nonneg_left hln hdS
    have e3 : ((d : ℝ) + 1) * S ≤ (2 * (d : ℝ)) * (800 * κ * L / ε) :=
      mul_le_mul (by linarith) hS hS0 (by positivity)
    have e4 : (2 * (d : ℝ)) * (800 * κ * L / ε) = 1600 * ((d : ℝ) * κ / ε) * L := by ring
    nlinarith
  have hB : q ≤ 216 * ((d : ℝ) * κ / ε) * L := by
    have e1 : 18 * L ^ 2 / ε ≤ 18 * (12 * κ) * L / ε := by
      apply div_le_div_of_nonneg_right _ hε0.le
      nlinarith
    have e2 : 18 * (12 * κ) * L / ε ≤ 216 * ((d : ℝ) * κ / ε) * L := by
      rw [show 216 * ((d : ℝ) * κ / ε) * L = 18 * (12 * ((d : ℝ) * κ)) * L / ε by ring]
      apply div_le_div_of_nonneg_right _ hε0.le
      have : κ ≤ (d : ℝ) * κ := by nlinarith
      nlinarith
    linarith
  have hRL : R ≤ 6616 * ((d : ℝ) * κ / ε) * LX := by
    have : R ≤ 6616 * ((d : ℝ) * κ / ε) * L := by linarith
    have hc : 0 ≤ 6616 * ((d : ℝ) * κ / ε) := by positivity
    nlinarith
  -- `log(2R/ε) ≤ 6 log X`
  have hdke : (d : ℝ) * κ / ε = X / 12 := by rw [hX]; ring
  have hie : 1 / ε ≤ X / 12 := by
    rw [hX, show 12 * (d : ℝ) * κ / ε / 12 = (d : ℝ) * κ * (1 / ε) by ring]
    have : 0 < 1 / ε := by positivity
    nlinarith
  have hY : 2 * R / ε ≤ 92 * X ^ 3 := by
    have e1 : 2 * R / ε = 2 * R * (1 / ε) := by ring
    have hR' : R ≤ 6616 * (X / 12) * X := by
      rw [← hdke]; have hc : 0 ≤ 6616 * ((d : ℝ) * κ / ε) := by positivity
      nlinarith
    have e2 : 2 * R * (1 / ε) ≤ 2 * (6616 * (X / 12) * X) * (X / 12) := by
      have : 0 ≤ 1 / ε := by positivity
      have h2R : 2 * R ≤ 2 * (6616 * (X / 12) * X) := by linarith
      exact mul_le_mul h2R hie this (by positivity)
    have e3 : 2 * (6616 * (X / 12) * X) * (X / 12) ≤ 92 * X ^ 3 := by
      have : 0 ≤ X ^ 3 := by positivity
      nlinarith
    linarith
  have hlogY : Real.log (2 * R / ε) ≤ 6 * LX := by
    have h1 : Real.log (2 * R / ε) ≤ Real.log (92 * X ^ 3) := Real.log_le_log (by positivity) hY
    have h2 : Real.log (92 * X ^ 3) ≤ 5 + Real.log (X ^ 3) := log_le_five_add _ (by positivity)
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have hKL : K ≤ 6 * CK * LX := by nlinarith
  calc K * R ≤ (6 * CK * LX) * (6616 * ((d : ℝ) * κ / ε) * LX) :=
        mul_le_mul hKL hRL hR0.le (by positivity)
    _ = 39696 * CK * ((d : ℝ) * κ / ε) * LX ^ 2 := by ring
    _ = 39696 * CK * ((d : ℝ) * κ / ε) * Real.log (12 * d * κ / ε) ^ 2 := rfl

end

end QCertBench.SSOSIM
