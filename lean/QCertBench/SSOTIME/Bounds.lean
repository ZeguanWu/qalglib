import QCertBench.SSOTIME.Riemann
import QCertBench.SSOTIME.Integrals

/-!
# SSOTIME: the bounds (29), (31), (33), (35), the step size and (9), (12)

Proves `invGapSum : InvGapSum`, `timeBounds : TimeBounds`, `stepSize : StepSize` and `mainBounds : MainBounds`.
* (29), (33): `unimodalSum` for `1/Δ*(s(v))` and `1/√Δ*(s(v)) = √(1/Δ*(s(v)))` on `[v_a, v_b]` with `m = v_M`; the
  monotonicity, `v_a ≤ v_M ≤ v_b` and `1/Δ*(s(v_M)) = κ² + 1` are item `SSOHAM`'s `schedule`.
* (31), (35): (26), (32) (`T1_eq`, `T2_eq`), (29), (33) and the integrals (30), (34).
* "`δ = Θ(ε/log κ)`, `q = Θ(log²κ/ε)`" with `ℓ = log(12κ) ≥ 1`: `q = ⌈8ℓ²/ε⌉`, `v_b − v_a ≥ log(2κ + 2) ≥ ℓ/2`
  (item `SSOHAM`'s `le_vb_sub_va`; `(2κ + 2)² ≥ 12κ`) and `δ ≤ L*/q` (item `SSOHAM`'s `grid`).
* (9), (12): `1/δ ≤ 18ℓ/ε`, `√2 ≤ 3/2`, `κ(1 + κ) ≤ 2κ²`, `√(κ² + 1) ≤ κ + 1`, `ℓ/ε ≥ 1`, `π < 3.15`.
-/

namespace QCertBench.SSOTIME

open MeasureTheory Set
open QCertBench.SSOHAM (gapStar sNat va vb vM Lstar qSteps delta sGrid)

noncomputable section

/-! ## (29) and (33) -/

theorem one_div_sqrt (x : ℝ) : 1 / Real.sqrt x = Real.sqrt (1 / x) := by
  rw [one_div, one_div, Real.sqrt_inv]

theorem deltaq_pos {κ : ℝ} (hκ : 1 ≤ κ) {q : ℕ} (hq : 1 ≤ q) : 0 < deltaq κ q := by
  have hab := (SSOHAM.schedule κ hκ).2.2.2.2.1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  exact div_pos (by linarith) hqR

/-- **`InvGapSum`**. -/
theorem invGapSum : InvGapSum := by
  intro κ q hκ hq
  obtain ⟨_, _, _, _, hab, _, _, _, haM, hMb, _, hM, hinc, hdec⟩ := SSOHAM.schedule κ hκ
  have hpos : ∀ s, 0 < gapStar κ s := gapStar_pos hκ
  -- (29)
  have h29 := unimodalSum (fun v => 1 / gapStar κ (sNat κ v)) (va κ) (vM κ) (vb κ) q hq hab ⟨haM, hMb⟩
    (fun v _ => (one_div_pos.2 (hpos _)).le) hinc hdec
  -- (33)
  have hinc2 : MonotoneOn (fun v => 1 / Real.sqrt (gapStar κ (sNat κ v))) (Icc (va κ) (vM κ)) := by
    intro v hv w hw hvw
    simp only [one_div_sqrt]
    exact Real.sqrt_le_sqrt (hinc hv hw hvw)
  have hdec2 : AntitoneOn (fun v => 1 / Real.sqrt (gapStar κ (sNat κ v))) (Icc (vM κ) (vb κ)) := by
    intro v hv w hw hvw
    simp only [one_div_sqrt]
    exact Real.sqrt_le_sqrt (hdec hv hw hvw)
  have h33 := unimodalSum (fun v => 1 / Real.sqrt (gapStar κ (sNat κ v))) (va κ) (vM κ) (vb κ) q hq hab
    ⟨haM, hMb⟩ (fun v _ => (one_div_pos.2 (Real.sqrt_pos.2 (hpos _))).le) hinc2 hdec2
  refine ⟨h29.trans_eq ?_, ?_, h33.trans_eq ?_, ?_⟩
  · rw [mul_one_div]
    rfl
  · rw [← hM]
    ring
  · rw [mul_one_div]
    rfl
  · rw [← hM, ← one_div_sqrt]
    ring

/-! ## (31) and (35) -/

/-- **`TimeBounds`**. -/
theorem timeBounds : TimeBounds := by
  intro κ q hκ hq
  obtain ⟨hS1, hM1, hS2, hM2⟩ := invGapSum κ q hκ hq
  obtain ⟨hI1, hI1v, hI2, hI2v⟩ := integrals κ hκ
  have hδ := deltaq_pos hκ hq
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [hI1, hI1v, hM1, one_div_mul_eq_div] at hS1
  rw [hI2, hI2v, hM2] at hS2
  have e : 1 / deltaq κ q * (Real.pi * κ / Real.sqrt 2) = Real.pi * κ / (Real.sqrt 2 * deltaq κ q) := by
    rw [one_div_mul_eq_div, div_div]
  rw [e] at hS2
  constructor
  · rw [T1_eq hκ]
    exact mul_le_mul_of_nonneg_left hS1 Real.pi_pos.le
  · rw [T2_eq hκ]
    exact mul_le_mul_of_nonneg_left hS2 Real.pi_pos.le

/-! ## The step size -/

theorem one_le_log12 {κ : ℝ} (hκ : 1 ≤ κ) : 1 ≤ Real.log (12 * κ) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  linarith

theorem Lstar_sq (κ : ℝ) : Lstar κ ^ 2 = 2 * Real.log (12 * κ) ^ 2 := by
  rw [Lstar, mul_pow, Real.sq_sqrt (by norm_num)]

/-- `log(12κ) ≤ 2 log(2κ + 2)`, as `(2κ + 2)² ≥ 12κ`. -/
theorem log12_le {κ : ℝ} (hκ : 1 ≤ κ) : Real.log (12 * κ) ≤ 2 * Real.log (2 * κ + 2) := by
  rw [← Real.log_rpow (show (0 : ℝ) < 2 * κ + 2 by linarith), Real.rpow_two]
  exact Real.log_le_log (by positivity) (by nlinarith)

/-- **`StepSize`**. -/
theorem stepSize : StepSize := by
  intro κ ε hκ hε hε1
  set ℓ := Real.log (12 * κ) with hℓdef
  have hℓ := one_le_log12 hκ
  have hℓ0 : 0 < ℓ := by linarith
  set q := qSteps κ ε with hqdef
  have hx : 4 * Lstar κ ^ 2 / ε = 8 * ℓ ^ 2 / ε := by rw [Lstar_sq, ← hℓdef]; ring
  have hq1 : 8 * ℓ ^ 2 / ε ≤ (q : ℝ) := by rw [← hx, hqdef, qSteps]; exact Nat.le_ceil _
  have hq2 : (q : ℝ) ≤ 9 * ℓ ^ 2 / ε := by
    have h1 : (q : ℝ) < 8 * ℓ ^ 2 / ε + 1 := by
      rw [← hx, hqdef, qSteps]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ ℓ ^ 2 / ε := by rw [le_div_iff₀ hε]; nlinarith
    have h3 : 9 * ℓ ^ 2 / ε = 8 * ℓ ^ 2 / ε + ℓ ^ 2 / ε := by ring
    linarith
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq1
  refine ⟨hq1, hq2, ?_, ?_⟩
  · -- `ε/(18ℓ) ≤ δ`
    have hlow : ℓ / 2 ≤ vb κ - va κ := by
      have := log12_le hκ
      have := SSOHAM.le_vb_sub_va hκ
      linarith
    calc ε / (18 * ℓ) = (ℓ / 2) / (9 * ℓ ^ 2 / ε) := by field_simp; ring
      _ ≤ (ℓ / 2) / (q : ℝ) := div_le_div_of_nonneg_left (by positivity) hqpos hq2
      _ ≤ (vb κ - va κ) / (q : ℝ) := div_le_div_of_nonneg_right hlow hqpos.le
      _ = deltaq κ q := rfl
  · -- `δ ≤ ε/(4√2 ℓ)`
    have hgrid := (SSOHAM.grid κ ε hκ hε).2.2.1
    have hL : 0 ≤ Lstar κ := (SSOHAM.Lstar_pos hκ).le
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs0 : 0 < Real.sqrt 2 := by positivity
    calc deltaq κ q = delta κ ε := rfl
      _ ≤ Lstar κ / (q : ℝ) := hgrid
      _ ≤ Lstar κ / (8 * ℓ ^ 2 / ε) := div_le_div_of_nonneg_left hL (by positivity) hq1
      _ = ε / (4 * Real.sqrt 2 * ℓ) := by
        rw [Lstar, ← hℓdef, div_eq_div_iff (by positivity) (by positivity)]
        have : Real.sqrt 2 * ℓ * (4 * Real.sqrt 2 * ℓ) = (Real.sqrt 2 * Real.sqrt 2) * (4 * ℓ ^ 2) := by ring
        have h8 : ε * (8 * ℓ ^ 2 / ε) = 8 * ℓ ^ 2 := by field_simp
        rw [this, hs, h8]
        ring

/-! ## (9) and (12) -/

theorem bound9_arith {p A B K : ℝ} (hp : 0 < p) (hp' : p < 3.15) (hK : 0 ≤ K) (hA : A ≤ 54 * K)
    (hB : B ≤ 4 * K) : p * (A + B) ≤ 200 * K := by
  have h1 : p * (A + B) ≤ p * (58 * K) := mul_le_mul_of_nonneg_left (by linarith) hp.le
  nlinarith

theorem bound12_arith {p A B K : ℝ} (hp : 0 < p) (hp' : p < 3.15) (hK : 0 ≤ K) (hA : A ≤ 18 * p * K)
    (hB : B ≤ 4 * K) : p * (A + B) ≤ 200 * K := by
  have h1 : p * (A + B) ≤ p * (18 * p * K + 4 * K) := mul_le_mul_of_nonneg_left (by linarith) hp.le
  have h2 : p * p ≤ 3.15 * 3.15 := by nlinarith
  nlinarith

/-- **`MainBounds`**. -/
theorem mainBounds : MainBounds := by
  intro κ ε hκ hε hε1
  have hκ0 : 0 < κ := by linarith
  refine ⟨rfl, fun _ => rfl, ?_, ?_⟩
  all_goals
    obtain ⟨_, _, hδlow, _⟩ := stepSize κ ε hκ hε hε1
    have hq := (SSOHAM.grid κ ε hκ hε).1
    obtain ⟨hT1, hT2⟩ := timeBounds κ (qSteps κ ε) hκ hq
    have hℓ := one_le_log12 hκ
    have hδ := deltaq_pos hκ hq
    set δ := deltaq κ (qSteps κ ε)
    set ℓ := Real.log (12 * κ)
    have hℓ0 : 0 < ℓ := by linarith
    -- `1/δ ≤ 18ℓ/ε`
    have hinvδ : 1 / δ ≤ 18 * ℓ / ε := by
      calc 1 / δ ≤ 1 / (ε / (18 * ℓ)) := one_div_le_one_div_of_le (by positivity) hδlow
        _ = 18 * ℓ / ε := one_div_div _ _
    have hℓε : 1 ≤ ℓ / ε := by rw [le_div_iff₀ hε]; linarith
    have hπ := Real.pi_lt_d2
    have hπ0 := Real.pi_pos
  · -- (9)
    have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have hA : Real.sqrt 2 * κ * (1 + κ) / δ ≤ 54 * (κ ^ 2 * ℓ / ε) := by
      have h1 : Real.sqrt 2 * κ * (1 + κ) ≤ 3 * κ ^ 2 := by
        calc Real.sqrt 2 * κ * (1 + κ) = Real.sqrt 2 * (κ * (1 + κ)) := by ring
          _ ≤ 3 / 2 * (κ * (1 + κ)) := mul_le_mul_of_nonneg_right hs2 (by positivity)
          _ ≤ 3 * κ ^ 2 := by nlinarith
      calc Real.sqrt 2 * κ * (1 + κ) / δ = (Real.sqrt 2 * κ * (1 + κ)) * (1 / δ) := by ring
        _ ≤ (3 * κ ^ 2) * (18 * ℓ / ε) := mul_le_mul h1 hinvδ (by positivity) (by positivity)
        _ = 54 * (κ ^ 2 * ℓ / ε) := by ring
    have hB : 2 * (κ ^ 2 + 1) ≤ 4 * (κ ^ 2 * ℓ / ε) := by
      have : κ ^ 2 * 1 ≤ κ ^ 2 * (ℓ / ε) := mul_le_mul_of_nonneg_left hℓε (by positivity)
      have e : κ ^ 2 * ℓ / ε = κ ^ 2 * (ℓ / ε) := by ring
      nlinarith
    have := bound9_arith hπ0 hπ (by positivity) hA hB
    calc T1 κ (qSteps κ ε) ≤ _ := hT1
      _ ≤ 200 * (κ ^ 2 * ℓ / ε) := this
      _ = 200 * κ ^ 2 * ℓ / ε := by ring
  · -- (12)
    have hs1 : 1 ≤ Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hA : Real.pi * κ / (Real.sqrt 2 * δ) ≤ 18 * Real.pi * (κ * ℓ / ε) := by
      calc Real.pi * κ / (Real.sqrt 2 * δ) ≤ Real.pi * κ / (1 * δ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right hs1 hδ.le)
        _ = (Real.pi * κ) * (1 / δ) := by ring
        _ ≤ (Real.pi * κ) * (18 * ℓ / ε) := mul_le_mul_of_nonneg_left hinvδ (by positivity)
        _ = 18 * Real.pi * (κ * ℓ / ε) := by ring
    have hB : 2 * Real.sqrt (κ ^ 2 + 1) ≤ 4 * (κ * ℓ / ε) := by
      have h1 : Real.sqrt (κ ^ 2 + 1) ≤ κ + 1 := by
        rw [add_comm]; exact SSOHAM.sqrt_one_add_sq_le hκ0.le
      have : κ * 1 ≤ κ * (ℓ / ε) := mul_le_mul_of_nonneg_left hℓε hκ0.le
      have e : κ * ℓ / ε = κ * (ℓ / ε) := by ring
      nlinarith
    have := bound12_arith hπ0 hπ (by positivity) hA hB
    calc T2 κ (qSteps κ ε) ≤ _ := hT2
      _ ≤ 200 * (κ * ℓ / ε) := this
      _ = 200 * κ * ℓ / ε := by ring

end

end QCertBench.SSOTIME
