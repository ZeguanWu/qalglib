import QCertBench.SSOHAM.Statement

/-!
# SSOHAM: the schedule and the grid (`Schedule`, `Grid`; SSO19 Supp. pp. 6–7, p. 3)

With `r = √(1 + κ²)`, `E = e^{v r/(√2κ)}`:
* (18): `s′(v) = r(E + κ²/E)/(2√2κ(1 + κ²))` and `Δ*(s(v))/2 = (r(E + κ²/E)/(2√2κ(1 + κ²)))²`, a rational identity in
  `E` and `κ` once `r²/(2κ²) = (1 + κ²)/(2κ²)` is substituted;
* (22): `e^{v_a r/(√2κ)} = κr − κ² =: X` and `X + 2κ² − κ²/X = 0` because `X² + 2κ²X − κ² = κ²(r² − 1 − κ²)`;
  `e^{v_b r/(√2κ)} = r + 1 =: Y` and `Y² − 2Y − κ² = r² − 1 − κ²`;
* (25), SSO19's route: `κ + 1/(4κ) ≤ r ≤ κ + 1` gives `Y ≤ κ + 2` and `X = κ(r − κ) ≥ 1/4`, so
  `v_b − v_a = (√2κ/r)(log Y − log X) ≤ √2 log(4(κ + 2)) ≤ √2 log(12κ)`; the lower bound (issue SSO-4): `X = κ/(r + κ)`,
  so `log Y − log X = log(r + 1) + log(r + κ) − log κ ≥ log(κ + 1) + log 2` and `√2κ/r ≥ 1`;
* `Δ*(s) = 1/(1 + κ²) + ((1 + κ²)s − κ²)²/(κ²(1 + κ²))`, which gives the minimum `1/(1 + κ²)` at
  `s = κ²/(1 + κ²) = s(v_M)` and the unimodality of `1/Δ*(s(v))` (issue SSO-8).
-/

namespace QCertBench.SSOHAM

open Set Real

noncomputable section

section Schedule

variable {κ : ℝ}

/-! ### Constants -/

theorem sqrt_one_add_sq_sq (κ : ℝ) : Real.sqrt (1 + κ ^ 2) ^ 2 = 1 + κ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem sqrt_one_add_sq_pos (κ : ℝ) : 0 < Real.sqrt (1 + κ ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

theorem lt_sqrt_one_add_sq (hκ : 0 ≤ κ) : κ < Real.sqrt (1 + κ ^ 2) :=
  (Real.lt_sqrt hκ).2 (by linarith)

theorem sqrt_one_add_sq_le (hκ : 0 ≤ κ) : Real.sqrt (1 + κ ^ 2) ≤ κ + 1 := by
  calc Real.sqrt (1 + κ ^ 2) ≤ Real.sqrt ((κ + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = κ + 1 := Real.sqrt_sq (by linarith)

/-- `κ + 1/(4κ) ≤ √(κ² + 1)` (Supp. p. 6). -/
theorem le_sqrt_one_add_sq (hκ : 1 ≤ κ) : κ + 1 / (4 * κ) ≤ Real.sqrt (1 + κ ^ 2) := by
  have hκ0 : 0 < κ := by linarith
  refine (Real.le_sqrt (by positivity) (by positivity)).2 ?_
  have h : 1 / (4 * κ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h2 : 0 ≤ 1 / (4 * κ) := by positivity
  have e : (κ + 1 / (4 * κ)) ^ 2 = κ ^ 2 + 1 / 2 + (1 / (4 * κ)) ^ 2 := by
    field_simp
    ring
  rw [e]
  nlinarith

theorem rate_pos (hκ : 0 < κ) : 0 < rate κ := by
  unfold rate
  have := sqrt_one_add_sq_pos κ
  positivity

/-- `(√2κ/√(1 + κ²)) L · rate κ = L`. -/
theorem mul_rate (hκ : 0 < κ) (L : ℝ) : Real.sqrt 2 * κ / Real.sqrt (1 + κ ^ 2) * L * rate κ = L := by
  have h1 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have h2 : Real.sqrt (1 + κ ^ 2) ≠ 0 := (sqrt_one_add_sq_pos κ).ne'
  have h3 : κ ≠ 0 := hκ.ne'
  unfold rate
  field_simp

theorem rate_sq (κ : ℝ) : rate κ ^ 2 = (1 + κ ^ 2) / (2 * κ ^ 2) := by
  unfold rate
  rw [div_pow, mul_pow, sqrt_one_add_sq_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- `s(v)` at a point where `e^{v·rate} = Y`. -/
theorem sNat_of_exp {v Y : ℝ} (hY : 0 < Y) (h : v * rate κ = Real.log Y) :
    sNat κ v = (Y + 2 * κ ^ 2 - κ ^ 2 * Y⁻¹) / (2 * (1 + κ ^ 2)) := by
  rw [sNat, h, Real.exp_neg, Real.exp_log hY]

/-! ### `Δ*` -/

/-- `Δ*(s) = 1/(1 + κ²) + ((1 + κ²)s − κ²)²/(κ²(1 + κ²))`. -/
theorem gapStar_eq (hκ : 0 < κ) (s : ℝ) :
    gapStar κ s = (1 + κ ^ 2)⁻¹ + ((1 + κ ^ 2) * s - κ ^ 2) ^ 2 / (κ ^ 2 * (1 + κ ^ 2)) := by
  have h1 : κ ≠ 0 := hκ.ne'
  have h2 : (1 + κ ^ 2) ≠ 0 := by positivity
  unfold gapStar
  field_simp
  ring

theorem gapStar_ge (hκ : 0 < κ) (s : ℝ) : (1 + κ ^ 2)⁻¹ ≤ gapStar κ s := by
  rw [gapStar_eq hκ s]
  have : 0 ≤ ((1 + κ ^ 2) * s - κ ^ 2) ^ 2 / (κ ^ 2 * (1 + κ ^ 2)) := by positivity
  linarith

theorem gapStar_pos' (hκ : 0 < κ) (s : ℝ) : 0 < gapStar κ s :=
  lt_of_lt_of_le (by positivity) (gapStar_ge hκ s)

theorem gapStar_sM (hκ : 0 < κ) : gapStar κ (κ ^ 2 / (1 + κ ^ 2)) = (1 + κ ^ 2)⁻¹ := by
  rw [gapStar_eq hκ]
  have h2 : (1 + κ ^ 2) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ h2, sub_self]
  simp

/-! ### (18) and monotonicity -/

theorem hasDerivAt_sNat_aux (κ v : ℝ) :
    HasDerivAt (sNat κ)
      (rate κ * (Real.exp (v * rate κ) + κ ^ 2 * Real.exp (-(v * rate κ))) / (2 * (1 + κ ^ 2))) v := by
  have h1 : HasDerivAt (fun v => v * rate κ) (rate κ) v := by
    simpa using (hasDerivAt_id v).mul_const (rate κ)
  have h1n : HasDerivAt (fun v => -(v * rate κ)) (-rate κ) v := by
    simpa using (hasDerivAt_id v).mul_const (-rate κ)
  have h2 := h1.exp
  have h3 := h1n.exp
  have h4 := ((h2.add_const (2 * κ ^ 2)).sub (h3.const_mul (κ ^ 2))).div_const (2 * (1 + κ ^ 2))
  have e : sNat κ = fun v =>
      (Real.exp (v * rate κ) + 2 * κ ^ 2 - κ ^ 2 * Real.exp (-(v * rate κ))) / (2 * (1 + κ ^ 2)) := rfl
  rw [e]
  convert h4 using 1
  ring

/-- The identity behind (18): `Δ*(s(v))/2 = s′(v)²`. -/
theorem gapStar_sNat (hκ : 0 < κ) (v : ℝ) :
    gapStar κ (sNat κ v) / 2 =
      (rate κ * (Real.exp (v * rate κ) + κ ^ 2 * Real.exp (-(v * rate κ))) / (2 * (1 + κ ^ 2))) ^ 2 := by
  have hE : 0 < Real.exp (v * rate κ) := Real.exp_pos _
  have h1 : κ ≠ 0 := hκ.ne'
  have h2 : (1 + κ ^ 2) ≠ 0 := by positivity
  have hE0 : Real.exp (v * rate κ) ≠ 0 := hE.ne'
  rw [div_pow, mul_pow, rate_sq κ, sNat, Real.exp_neg]
  unfold gapStar
  field_simp
  ring

/-- **Eq. (18)**: `∂_v s = √(Δ*(s)/2)` for every real `v`. -/
theorem hasDerivAt_sNat (hκ : 0 < κ) (v : ℝ) :
    HasDerivAt (sNat κ) (Real.sqrt (gapStar κ (sNat κ v) / 2)) v := by
  rw [gapStar_sNat hκ v, Real.sqrt_sq]
  · exact hasDerivAt_sNat_aux κ v
  · have := rate_pos hκ
    have := Real.exp_pos (v * rate κ)
    have := Real.exp_pos (-(v * rate κ))
    positivity

theorem strictMono_sNat (hκ : 0 < κ) : StrictMono (sNat κ) := by
  refine strictMono_of_deriv_pos fun v => ?_
  rw [(hasDerivAt_sNat_aux κ v).deriv]
  have := rate_pos hκ
  have := Real.exp_pos (v * rate κ)
  have := Real.exp_pos (-(v * rate κ))
  positivity

/-! ### (22), `v_M` and (25) -/

theorem sNat_va (hκ : 1 ≤ κ) : sNat κ (va κ) = 0 := by
  have hκ0 : 0 < κ := by linarith
  have hX : 0 < κ * Real.sqrt (1 + κ ^ 2) - κ ^ 2 := by
    have := lt_sqrt_one_add_sq hκ0.le
    nlinarith
  rw [va, sNat_of_exp hX (mul_rate hκ0 _)]
  have hr2 := sqrt_one_add_sq_sq κ
  generalize Real.sqrt (1 + κ ^ 2) = r at hX hr2 ⊢
  have key : (κ * r - κ ^ 2) ^ 2 + 2 * κ ^ 2 * (κ * r - κ ^ 2) - κ ^ 2 = 0 := by
    linear_combination κ ^ 2 * hr2
  have hX0 : κ * r - κ ^ 2 ≠ 0 := hX.ne'
  have hinv : κ ^ 2 * (κ * r - κ ^ 2)⁻¹ = κ * r - κ ^ 2 + 2 * κ ^ 2 := by
    rw [mul_inv_eq_iff_eq_mul₀ hX0]
    linear_combination (-1 : ℝ) * key
  rw [hinv, sub_self, zero_div]

theorem sNat_vb (hκ : 1 ≤ κ) : sNat κ (vb κ) = 1 := by
  have hκ0 : 0 < κ := by linarith
  have hY : 0 < Real.sqrt (1 + κ ^ 2) + 1 := by linarith [sqrt_one_add_sq_pos κ]
  rw [vb, sNat_of_exp hY (mul_rate hκ0 _)]
  have hr2 := sqrt_one_add_sq_sq κ
  generalize Real.sqrt (1 + κ ^ 2) = r at hY hr2 ⊢
  have hD : (2 * (1 + κ ^ 2)) ≠ 0 := by positivity
  rw [div_eq_one_iff_eq hD]
  have key : (r + 1) ^ 2 + 2 * κ ^ 2 * (r + 1) - κ ^ 2 = 2 * (1 + κ ^ 2) * (r + 1) := by
    linear_combination hr2
  have hY0 : r + 1 ≠ 0 := hY.ne'
  field_simp
  linear_combination key

theorem sNat_vM (hκ : 1 ≤ κ) : sNat κ (vM κ) = κ ^ 2 / (1 + κ ^ 2) := by
  have hκ0 : 0 < κ := by linarith
  rw [vM, sNat_of_exp hκ0 (mul_rate hκ0 _)]
  have h1 : κ ≠ 0 := hκ0.ne'
  have h2 : (1 + κ ^ 2) ≠ 0 := by positivity
  field_simp
  ring

/-- `v_b − v_a = (√2κ/r)(log Y − log X)` with `Y = r + 1`, `X = κr − κ²`. -/
theorem vb_sub_va (κ : ℝ) :
    vb κ - va κ = Real.sqrt 2 * κ / Real.sqrt (1 + κ ^ 2) *
      (Real.log (Real.sqrt (1 + κ ^ 2) + 1) - Real.log (κ * Real.sqrt (1 + κ ^ 2) - κ ^ 2)) := by
  unfold vb va
  ring

/-- **Eq. (25)**, SSO19's route: `v_b − v_a ≤ √2 log((κ + 2)/(1/4)) ≤ √2 log(12κ) = L*`. -/
theorem vb_sub_va_le (hκ : 1 ≤ κ) : vb κ - va κ ≤ Lstar κ := by
  have hκ0 : 0 < κ := by linarith
  set r := Real.sqrt (1 + κ ^ 2) with hr
  have hr0 : 0 < r := sqrt_one_add_sq_pos κ
  have hκr : κ < r := lt_sqrt_one_add_sq hκ0.le
  have hrle : r ≤ κ + 1 := sqrt_one_add_sq_le hκ0.le
  have hrge : κ + 1 / (4 * κ) ≤ r := le_sqrt_one_add_sq hκ
  have hX4 : 1 / 4 ≤ κ * r - κ ^ 2 := by
    have : κ * (1 / (4 * κ)) = 1 / 4 := by field_simp
    nlinarith
  have hXpos : 0 < κ * r - κ ^ 2 := by linarith
  have hX1 : κ * r - κ ^ 2 ≤ 1 := by
    have h := sqrt_one_add_sq_sq κ
    rw [← hr] at h
    nlinarith
  have hY : r + 1 ≤ κ + 2 := by linarith
  have hlogY : Real.log (r + 1) ≤ Real.log (κ + 2) := Real.log_le_log (by linarith) hY
  have hlogX : Real.log (1 / 4) ≤ Real.log (κ * r - κ ^ 2) := Real.log_le_log (by norm_num) hX4
  have hdiff0 : 0 ≤ Real.log (r + 1) - Real.log (κ * r - κ ^ 2) := by
    have h1 : 0 ≤ Real.log (r + 1) := Real.log_nonneg (by linarith)
    have h2 : Real.log (κ * r - κ ^ 2) ≤ 0 := Real.log_nonpos hXpos.le hX1
    linarith
  have hpre : Real.sqrt 2 * κ / r ≤ Real.sqrt 2 := by
    rw [div_le_iff₀ hr0]
    have := Real.sqrt_nonneg 2
    nlinarith
  have h12 : Real.log (κ + 2) - Real.log (1 / 4) ≤ Real.log (12 * κ) := by
    rw [← Real.log_div (by linarith) (by norm_num)]
    exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by norm_num)]; linarith)
  rw [vb_sub_va, ← hr, Lstar]
  calc Real.sqrt 2 * κ / r * (Real.log (r + 1) - Real.log (κ * r - κ ^ 2))
      ≤ Real.sqrt 2 * (Real.log (r + 1) - Real.log (κ * r - κ ^ 2)) :=
        mul_le_mul_of_nonneg_right hpre hdiff0
    _ ≤ Real.sqrt 2 * Real.log (12 * κ) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 2)

/-- `log(2κ + 2) ≤ v_b − v_a` (issue SSO-4). -/
theorem le_vb_sub_va (hκ : 1 ≤ κ) : Real.log (2 * κ + 2) ≤ vb κ - va κ := by
  have hκ0 : 0 < κ := by linarith
  set r := Real.sqrt (1 + κ ^ 2) with hr
  have hr2 : r ^ 2 = 1 + κ ^ 2 := sqrt_one_add_sq_sq κ
  have hr0 : 0 < r := sqrt_one_add_sq_pos κ
  have hκr : κ < r := lt_sqrt_one_add_sq hκ0.le
  have hX : κ * r - κ ^ 2 = κ / (r + κ) := by
    have : r + κ ≠ 0 := by linarith
    field_simp
    linear_combination hr2
  have hlog : Real.log (r + 1) - Real.log (κ * r - κ ^ 2) = Real.log (r + 1) + Real.log (r + κ) - Real.log κ := by
    rw [hX, Real.log_div hκ0.ne' (by linarith)]
    ring
  have hge : Real.log (2 * κ + 2) ≤ Real.log (r + 1) + Real.log (r + κ) - Real.log κ := by
    have e : Real.log (2 * κ + 2) = Real.log (κ + 1) + Real.log (2 * κ) - Real.log κ := by
      rw [Real.log_mul (by norm_num) hκ0.ne', show 2 * κ + 2 = 2 * (κ + 1) by ring,
        Real.log_mul (by norm_num) (by linarith)]
      ring
    rw [e]
    have h1 : Real.log (κ + 1) ≤ Real.log (r + 1) := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (2 * κ) ≤ Real.log (r + κ) := Real.log_le_log (by linarith) (by linarith)
    linarith
  have hlog0 : 0 ≤ Real.log (2 * κ + 2) := Real.log_nonneg (by linarith)
  have hpre : 1 ≤ Real.sqrt 2 * κ / r := by
    rw [le_div_iff₀ hr0, one_mul]
    have hs : r ^ 2 ≤ (Real.sqrt 2 * κ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hr2]
      nlinarith
    exact (pow_le_pow_iff_left₀ hr0.le (by positivity) two_ne_zero).1 hs
  rw [vb_sub_va, ← hr, hlog]
  calc Real.log (2 * κ + 2) ≤ Real.log (r + 1) + Real.log (r + κ) - Real.log κ := hge
    _ = 1 * (Real.log (r + 1) + Real.log (r + κ) - Real.log κ) := (one_mul _).symm
    _ ≤ Real.sqrt 2 * κ / r * (Real.log (r + 1) + Real.log (r + κ) - Real.log κ) :=
        mul_le_mul_of_nonneg_right hpre (by linarith)

/-! ### Unimodality of `1/Δ*(s(v))` -/

theorem gapStar_anti (hκ : 0 < κ) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ κ ^ 2 / (1 + κ ^ 2)) :
    gapStar κ t ≤ gapStar κ s := by
  rw [gapStar_eq hκ, gapStar_eq hκ]
  have h2 : 0 < 1 + κ ^ 2 := by positivity
  have hb : (1 + κ ^ 2) * t - κ ^ 2 ≤ 0 := by
    rw [le_div_iff₀ h2] at ht
    linarith
  have hst' : (1 + κ ^ 2) * s - κ ^ 2 ≤ (1 + κ ^ 2) * t - κ ^ 2 := by nlinarith
  have hsq : ((1 + κ ^ 2) * t - κ ^ 2) ^ 2 ≤ ((1 + κ ^ 2) * s - κ ^ 2) ^ 2 := by nlinarith
  have := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ κ ^ 2 * (1 + κ ^ 2))
  linarith

theorem gapStar_mono (hκ : 0 < κ) {s t : ℝ} (hs : κ ^ 2 / (1 + κ ^ 2) ≤ s) (hst : s ≤ t) :
    gapStar κ s ≤ gapStar κ t := by
  rw [gapStar_eq hκ, gapStar_eq hκ]
  have h2 : 0 < 1 + κ ^ 2 := by positivity
  have hb : 0 ≤ (1 + κ ^ 2) * s - κ ^ 2 := by
    rw [div_le_iff₀ h2] at hs
    linarith
  have hst' : (1 + κ ^ 2) * s - κ ^ 2 ≤ (1 + κ ^ 2) * t - κ ^ 2 := by nlinarith
  have hsq : ((1 + κ ^ 2) * s - κ ^ 2) ^ 2 ≤ ((1 + κ ^ 2) * t - κ ^ 2) ^ 2 := by nlinarith
  have := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ κ ^ 2 * (1 + κ ^ 2))
  linarith

/-- **`Schedule`**. -/
theorem schedule : Schedule := by
  intro κ hκ
  have hκ0 : 0 < κ := by linarith
  have hmono := strictMono_sNat hκ0
  have hsa := sNat_va hκ
  have hsb := sNat_vb hκ
  have hsM := sNat_vM hκ
  have h2 : 0 < 1 + κ ^ 2 := by positivity
  have hsM0 : 0 ≤ κ ^ 2 / (1 + κ ^ 2) := by positivity
  have hsM1 : κ ^ 2 / (1 + κ ^ 2) ≤ 1 := by rw [div_le_one h2]; linarith
  have haM : va κ ≤ vM κ := hmono.le_iff_le.1 (by rw [hsa, hsM]; exact hsM0)
  have hMb : vM κ ≤ vb κ := hmono.le_iff_le.1 (by rw [hsM, hsb]; exact hsM1)
  have hlow := le_vb_sub_va hκ
  have hlog : 0 < Real.log (2 * κ + 2) := Real.log_pos (by linarith)
  refine ⟨hasDerivAt_sNat hκ0, hmono, hsa, hsb, by linarith, hlow, vb_sub_va_le hκ, gapStar_ge hκ0, haM, hMb,
    hsM, ?_, ?_, ?_⟩
  · rw [hsM, gapStar_sM hκ0, one_div, inv_inv]
    ring
  · intro v hv w hw hvw
    have hsw : sNat κ w ≤ κ ^ 2 / (1 + κ ^ 2) := by rw [← hsM]; exact hmono.monotone hw.2
    exact one_div_le_one_div_of_le (gapStar_pos' hκ0 _) (gapStar_anti hκ0 (hmono.monotone hvw) hsw)
  · intro v hv w hw hvw
    have hsv : κ ^ 2 / (1 + κ ^ 2) ≤ sNat κ v := by rw [← hsM]; exact hmono.monotone hv.1
    exact one_div_le_one_div_of_le (gapStar_pos' hκ0 _) (gapStar_mono hκ0 hsv (hmono.monotone hvw))

end Schedule

/-! ### The grid -/

theorem Lstar_pos {κ : ℝ} (hκ : 1 ≤ κ) : 0 < Lstar κ := by
  unfold Lstar
  have : 0 < Real.log (12 * κ) := Real.log_pos (by linarith)
  have := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
  positivity

/-- **`Grid`**. -/
theorem grid : Grid := by
  intro κ ε hκ hε
  have hκ0 : 0 < κ := by linarith
  have hL := Lstar_pos hκ
  have hq : 1 ≤ qSteps κ ε := by
    unfold qSteps
    exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by positivity)))
  have hqR : (0 : ℝ) < (qSteps κ ε : ℝ) := by exact_mod_cast hq
  have hdiff : 0 < vb κ - va κ := lt_of_lt_of_le (Real.log_pos (by linarith)) (le_vb_sub_va hκ)
  have hδ : 0 < delta κ ε := div_pos hdiff hqR
  have hv0 : vGrid κ ε 0 = va κ := by simp [vGrid]
  have hvq : vGrid κ ε (qSteps κ ε) = vb κ := by
    unfold vGrid delta
    rw [mul_div_cancel₀ _ hqR.ne']
    ring
  have hmono := strictMono_sNat hκ0
  refine ⟨hq, hδ, div_le_div_of_nonneg_right (vb_sub_va_le hκ) hqR.le, hv0, hvq, ?_, ?_, ?_, ?_⟩
  · rw [sGrid, hv0, sNat_va hκ]
  · rw [sGrid, hvq, sNat_vb hκ]
  · intro i j hij
    unfold vGrid
    have : (i : ℝ) < j := by exact_mod_cast hij
    nlinarith
  · intro j hj
    have hjR : (j : ℝ) ≤ qSteps κ ε := by exact_mod_cast hj
    have h1 : va κ ≤ vGrid κ ε j := by
      unfold vGrid
      have : 0 ≤ (j : ℝ) * delta κ ε := mul_nonneg (Nat.cast_nonneg j) hδ.le
      linarith
    have h2 : vGrid κ ε j ≤ vb κ := by
      rw [← hvq]
      unfold vGrid
      nlinarith
    constructor
    · rw [← sNat_va hκ]
      exact hmono.monotone h1
    · rw [← sNat_vb hκ]
      exact hmono.monotone h2

end

end QCertBench.SSOHAM
