import QCertBench.HHL.Filters

/-!
# HHL: Lemma 2

`‖|h(λ₁)⟩ − |h(λ₂)⟩‖ ≤ (π/2)κ|λ₁ − λ₂|`, piece by piece (HHL's proof bounds the derivative on each
piece; here the same bounds are written as differences):
* below `1/2κ`, `|h⟩` is constant;
* on `[1/2κ, 1/κ]`, `|h⟩ = (√3/2, ½ sin θ, ½ cos θ)` with `θ = πκλ − π/2`, so
  `‖Δh‖ = |sin(Δθ/2)| ≤ |Δθ|/2 = (π/2)κ|Δλ|`;
* above `1/κ`, `g = 0` and `f = 1/2κλ ≤ 1/2`, so `(Δ√(1 − f²))² ≤ (Δf)²/3` and `|Δf| ≤ (κ/2)|Δλ|`,
  hence `‖Δh‖ ≤ κ|Δλ|/√3` (HHL's derivative `≤ κ` there; the correct value is `≤ κ/√3`, HHL-3);

and the pieces are joined by the triangle inequality.
-/

namespace QCertBench.HHL

open Matrix

noncomputable section

variable {κ : ℝ}

lemma norm_flag_sub_sq (κ x y : ℝ) :
    ‖flagState κ x - flagState κ y‖ ^ 2 =
      (Real.sqrt (1 - filterF κ x ^ 2 - filterG κ x ^ 2) -
          Real.sqrt (1 - filterF κ y ^ 2 - filterG κ y ^ 2)) ^ 2 +
        (filterF κ x - filterF κ y) ^ 2 + (filterG κ x - filterG κ y) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp only [flagState, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma filter_le_low (hκ : 0 < κ) {x : ℝ} (hx : x ≤ 1 / (2 * κ)) :
    filterF κ x = 0 ∧ filterG κ x = 1 / 2 := by
  rcases hx.lt_or_eq with h | h
  · exact filter_low hκ h
  · subst h
    rw [(filter_mid hκ le_rfl (half_lt hκ).le).1, (filter_mid hκ le_rfl (half_lt hκ).le).2,
      midArg_bot κ, Real.sin_zero, Real.cos_zero]
    norm_num

lemma norm_le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

/-- The low piece. -/
lemma piece_low (hκ : 0 < κ) {x y : ℝ} (hx : x ≤ 1 / (2 * κ)) (hy : y ≤ 1 / (2 * κ)) :
    ‖flagState κ x - flagState κ y‖ ≤ Real.pi / 2 * κ * |x - y| := by
  have h := norm_flag_sub_sq κ x y
  rw [(filter_le_low hκ hx).1, (filter_le_low hκ hx).2, (filter_le_low hκ hy).1,
    (filter_le_low hκ hy).2] at h
  have h0 : ‖flagState κ x - flagState κ y‖ = 0 := by
    have : ‖flagState κ x - flagState κ y‖ ^ 2 = 0 := by rw [h]; ring
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  rw [h0]
  have := Real.pi_pos
  positivity

/-- The middle piece. -/
lemma piece_mid (hκ : 0 < κ) {x y : ℝ} (hx1 : 1 / (2 * κ) ≤ x) (hx2 : x ≤ 1 / κ)
    (hy1 : 1 / (2 * κ) ≤ y) (hy2 : y ≤ 1 / κ) :
    ‖flagState κ x - flagState κ y‖ ≤ Real.pi / 2 * κ * |x - y| := by
  have h := norm_flag_sub_sq κ x y
  obtain ⟨fx, gx⟩ := filter_mid hκ hx1 hx2
  obtain ⟨fy, gy⟩ := filter_mid hκ hy1 hy2
  set a := midArg κ x
  set b := midArg κ y
  have qx : 1 - filterF κ x ^ 2 - filterG κ x ^ 2 = 3 / 4 := by
    rw [fx, gx]; nlinarith [Real.sin_sq_add_cos_sq a]
  have qy : 1 - filterF κ y ^ 2 - filterG κ y ^ 2 = 3 / 4 := by
    rw [fy, gy]; nlinarith [Real.sin_sq_add_cos_sq b]
  rw [qx, qy, sub_self, fx, gx, fy, gy] at h
  have hid : (1 / 2 * Real.sin a - 1 / 2 * Real.sin b) ^ 2 +
      (1 / 2 * Real.cos a - 1 / 2 * Real.cos b) ^ 2 = Real.sin ((a - b) / 2) ^ 2 := by
    have hc : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
      rw [show a - b = 2 * ((a - b) / 2) by ring, Real.cos_two_mul, Real.cos_sq']
      ring_nf
    have hs2 : Real.sin ((a - b) / 2) ^ 2 = (1 - Real.cos (a - b)) / 2 := by linarith
    rw [hs2, Real.cos_sub]
    linear_combination (1 / 4) * Real.sin_sq_add_cos_sq a + (1 / 4) * Real.sin_sq_add_cos_sq b
  have hab : a - b = Real.pi * κ * (x - y) := by
    simp only [a, b, midArg_eq hκ]; ring
  have hs : Real.sin ((a - b) / 2) ^ 2 ≤ ((a - b) / 2) ^ 2 := by
    have := Real.abs_sin_le_abs (x := (a - b) / 2)
    nlinarith [abs_nonneg (Real.sin ((a - b) / 2)), sq_abs (Real.sin ((a - b) / 2)),
      sq_abs ((a - b) / 2)]
  have hsq : ‖flagState κ x - flagState κ y‖ ^ 2 ≤ (Real.pi / 2 * κ * |x - y|) ^ 2 := by
    rw [h, show (0 : ℝ) ^ 2 + (1 / 2 * Real.sin a - 1 / 2 * Real.sin b) ^ 2 +
        (1 / 2 * Real.cos a - 1 / 2 * Real.cos b) ^ 2 =
        (1 / 2 * Real.sin a - 1 / 2 * Real.sin b) ^ 2 +
        (1 / 2 * Real.cos a - 1 / 2 * Real.cos b) ^ 2 by ring, hid,
      mul_pow, sq_abs]
    calc Real.sin ((a - b) / 2) ^ 2 ≤ ((a - b) / 2) ^ 2 := hs
      _ = (Real.pi / 2 * κ) ^ 2 * (x - y) ^ 2 := by rw [hab]; ring
  exact norm_le_of_sq_le (by have := Real.pi_pos; positivity) hsq

/-- `(u − v)² ≤ (p − q)²/3` when `u = √(1 − p²)`, `v = √(1 − q²)` and `0 ≤ p, q ≤ 1/2`. -/
lemma high_core {p q u v : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hp : p ≤ 1 / 2) (hq : q ≤ 1 / 2)
    (hu : u ^ 2 = 1 - p ^ 2) (hv : v ^ 2 = 1 - q ^ 2) (hu0 : Real.sqrt 3 / 2 ≤ u)
    (hv0 : Real.sqrt 3 / 2 ≤ v) : (u - v) ^ 2 ≤ (p - q) ^ 2 / 3 := by
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s0 := Real.sqrt_nonneg 3
  have hsum : 3 ≤ (u + v) ^ 2 := by nlinarith
  have hprod : (u - v) ^ 2 * (u + v) ^ 2 = (p - q) ^ 2 * (p + q) ^ 2 := by
    have : (u - v) * (u + v) = (q - p) * (q + p) := by nlinarith
    calc (u - v) ^ 2 * (u + v) ^ 2 = ((u - v) * (u + v)) ^ 2 := by ring
      _ = ((q - p) * (q + p)) ^ 2 := by rw [this]
      _ = (p - q) ^ 2 * (p + q) ^ 2 := by ring
  have hfs : (p + q) ^ 2 ≤ 1 := by nlinarith
  rw [le_div_iff₀ (by norm_num)]
  have e1 : (u - v) ^ 2 * 3 ≤ (u - v) ^ 2 * (u + v) ^ 2 :=
    mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  have e2 : (p - q) ^ 2 * (p + q) ^ 2 ≤ (p - q) ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hfs (sq_nonneg _)
  linarith

/-- `(f(x) − f(y))² ≤ (κ/2)²(x − y)²` above `1/κ`. -/
lemma high_f (hκ : 0 < κ) {x y : ℝ} (hx : 1 / κ ≤ x) (hy : 1 / κ ≤ y) :
    (filterF κ x - filterF κ y) ^ 2 ≤ κ ^ 2 / 4 * (x - y) ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hkx : 1 ≤ κ * x := by rw [div_le_iff₀ hκ] at hx; linarith
  have hky : 1 ≤ κ * y := by rw [div_le_iff₀ hκ] at hy; linarith
  have hP : 1 ≤ ((κ * x) * (κ * y)) ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hkx hky)
  have e : filterF κ x - filterF κ y = (y - x) / (2 * κ * x * y) := by
    rw [(filter_high hx).1, (filter_high hy).1]
    field_simp
  rw [e, div_pow, div_le_iff₀ (by positivity)]
  have eq : κ ^ 2 / 4 * (x - y) ^ 2 * (2 * κ * x * y) ^ 2 = (x - y) ^ 2 * ((κ * x) * (κ * y)) ^ 2 := by
    ring
  rw [eq]
  calc (y - x) ^ 2 = (x - y) ^ 2 * 1 := by ring
    _ ≤ (x - y) ^ 2 * ((κ * x) * (κ * y)) ^ 2 := mul_le_mul_of_nonneg_left hP (sq_nonneg _)

/-- The high piece. -/
lemma piece_high (hκ : 0 < κ) {x y : ℝ} (hx : 1 / κ ≤ x) (hy : 1 / κ ≤ y) :
    ‖flagState κ x - flagState κ y‖ ≤ Real.pi / 2 * κ * |x - y| := by
  have h := norm_flag_sub_sq κ x y
  have bx := filter_bounds hκ x
  have by' := filter_bounds hκ y
  have nx := nothingAmp_sq hκ x
  have ny := nothingAmp_sq hκ y
  have nxg := nothingAmp_ge hκ x
  have nyg := nothingAmp_ge hκ y
  have gx0 := (filter_high hx).2
  have gy0 := (filter_high hy).2
  rw [gx0] at nx
  rw [gy0] at ny
  have hn := high_core bx.1 by'.1 bx.2.2.1 by'.2.2.1 (by rw [nx]; ring) (by rw [ny]; ring) nxg nyg
  have hfd := high_f hκ hx hy
  have hsq : ‖flagState κ x - flagState κ y‖ ^ 2 ≤ (Real.pi / 2 * κ * |x - y|) ^ 2 := by
    rw [h, gx0, gy0, mul_pow, mul_pow, sq_abs]
    have h4 : (nothingAmp κ x - nothingAmp κ y) ^ 2 + (filterF κ x - filterF κ y) ^ 2 ≤
        κ ^ 2 / 3 * (x - y) ^ 2 := by linarith
    have hpi : (1 : ℝ) / 3 ≤ Real.pi ^ 2 / 4 := by nlinarith [Real.pi_gt_three]
    have h5 : κ ^ 2 / 3 * (x - y) ^ 2 ≤ (Real.pi / 2) ^ 2 * κ ^ 2 * (x - y) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hpi (by positivity : (0 : ℝ) ≤ κ ^ 2 * (x - y) ^ 2)
      nlinarith [this]
    have h6 : (0 - 0 : ℝ) ^ 2 = 0 := by ring
    simp only [nothingAmp] at h4
    rw [gx0, gy0] at h4
    linarith
  exact norm_le_of_sq_le (by have := Real.pi_pos; positivity) hsq

/-- Joining two pieces at `m`. -/
lemma glue {x m y L : ℝ} (hxm : x ≤ m) (hmy : m ≤ y)
    (h1 : ‖flagState κ x - flagState κ m‖ ≤ L * |x - m|)
    (h2 : ‖flagState κ m - flagState κ y‖ ≤ L * |m - y|) :
    ‖flagState κ x - flagState κ y‖ ≤ L * |x - y| := by
  rw [abs_of_nonpos (by linarith : x - m ≤ 0)] at h1
  rw [abs_of_nonpos (by linarith : m - y ≤ 0)] at h2
  rw [abs_of_nonpos (by linarith : x - y ≤ 0)]
  calc ‖flagState κ x - flagState κ y‖
      = ‖(flagState κ x - flagState κ m) + (flagState κ m - flagState κ y)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖flagState κ x - flagState κ m‖ + ‖flagState κ m - flagState κ y‖ := norm_add_le _ _
    _ ≤ L * -(x - m) + L * -(m - y) := add_le_add h1 h2
    _ = L * -(x - y) := by ring

lemma lip_le (hκ : 0 < κ) {x y : ℝ} (hxy : x ≤ y) :
    ‖flagState κ x - flagState κ y‖ ≤ Real.pi / 2 * κ * |x - y| := by
  have hb := (half_lt hκ).le
  set b1 := 1 / (2 * κ)
  set b2 := 1 / κ
  rcases le_or_gt y b1 with hy1 | hy1
  · exact piece_low hκ (hxy.trans hy1) hy1
  rcases le_or_gt x b2 with hx2 | hx2
  · rcases le_or_gt x b1 with hx1 | hx1
    · -- x ≤ b1 < y
      rcases le_or_gt y b2 with hy2 | hy2
      · exact glue hx1 hy1.le (piece_low hκ hx1 le_rfl) (piece_mid hκ le_rfl hb hy1.le hy2)
      · refine glue hx1 hy1.le (piece_low hκ hx1 le_rfl) ?_
        exact glue hb hy2.le (piece_mid hκ le_rfl hb hb le_rfl) (piece_high hκ le_rfl hy2.le)
    · -- b1 < x ≤ b2
      rcases le_or_gt y b2 with hy2 | hy2
      · exact piece_mid hκ hx1.le hx2 hy1.le hy2
      · exact glue hx2 hy2.le (piece_mid hκ hx1.le hx2 hb le_rfl) (piece_high hκ le_rfl hy2.le)
  · exact piece_high hκ hx2.le (hx2.le.trans hxy)

/-- **Lemma 2**, `c = π/2`. -/
lemma flag_lipschitz (hκ : 0 < κ) (x y : ℝ) :
    ‖flagState κ x - flagState κ y‖ ≤ Real.pi / 2 * κ * |x - y| := by
  rcases le_total x y with h | h
  · exact lip_le hκ h
  · rw [norm_sub_rev, abs_sub_comm]
    exact lip_le hκ h

/-- `‖u − v‖ = √(2(1 − Re⟨u|v⟩))` for the unit vectors `|h⟩`. -/
lemma norm_flag_sub_eq (hκ : 0 < κ) (x y : ℝ) :
    ‖flagState κ x - flagState κ y‖ =
      Real.sqrt (2 * (1 - (inner ℂ (flagState κ x) (flagState κ y)).re)) := by
  have h := @norm_sub_sq ℂ _ _ _ _ (flagState κ x) (flagState κ y)
  rw [flagState_norm_eq_one hκ, flagState_norm_eq_one hκ] at h
  rw [← Real.sqrt_sq (norm_nonneg (flagState κ x - flagState κ y)), h]
  congr 1
  simp only [RCLike.re_to_complex]
  ring

/-- **The claim `Lemma2`.** -/
theorem lemma2 : Lemma2 := by
  intro κ hκ x y
  refine ⟨norm_flag_sub_eq hκ x y, flag_lipschitz hκ x y, ?_⟩
  have h1 := flag_lipschitz hκ x y
  have h2 := norm_flag_sub_eq hκ x y
  have hsq : ‖flagState κ x - flagState κ y‖ ^ 2 =
      2 * (1 - (inner ℂ (flagState κ x) (flagState κ y)).re) := by
    have h := @norm_sub_sq ℂ _ _ _ _ (flagState κ x) (flagState κ y)
    rw [flagState_norm_eq_one hκ, flagState_norm_eq_one hκ] at h
    rw [h]
    simp only [RCLike.re_to_complex]
    ring
  have h3 : ‖flagState κ x - flagState κ y‖ ^ 2 ≤ (Real.pi / 2 * κ * |x - y|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [hsq, mul_pow, sq_abs] at h3
  nlinarith [h3]

end

end QCertBench.HHL
