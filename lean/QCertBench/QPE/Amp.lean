import QCertBench.QPE.Defs

/-!
# QPE: the amplitudes as geometric series (CEMM (5.3)–(5.4), (C1)–(C3))

The amplitude `amp m φ x` is the normalized geometric series `2^{-m} ∑_{y<2^m} e(v)^y` with
`e(v) = e^{2πiv}` and `v = φ - x/2^m` (`geo`). This file proves the facts about it that CEMM's
§5 and Appendix C use:
* it depends on `v` only modulo `1`, and it is `1` when `v` is an integer;
* `|e(v) - 1| = 2|sin πv|`, with Jordan's inequality `|sin πw| ≥ 2|w|` for `|w| ≤ 1/2` and
  `|sin πv| ≤ π|v|`;
* the closed form (5.3), the lower bound `2/π` of (5.4), and the upper bound (C3)
  `|α| ≤ 1/(2^{m+1}|v|)`;
* the exact case: for integers `a, x < 2^m`, the series for `v = (a - x)/2^m` is `[x = a]`;
* the tail sum (C5)–(C9): `∑_{t, |t + c| > k} 1/(4(t + c)²) < 1/(2k - 1)` for `0 < |c| ≤ 1/2`, over
  any finite set of integers `t`. CEMM compares the sum with an integral; here the same bound
  `1/u² ≤ ∫_{u-1}^{u} dt/t²` is used in its telescoping form.
-/

namespace QCertBench.QPE

noncomputable section

/-- `e(v) = e^{2πiv}`. -/
def ex (v : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (v : ℂ))

/-- The normalized geometric series `2^{-m} ∑_{y<2^m} e(v)^y`. -/
def geo (m : ℕ) (v : ℝ) : ℂ :=
  ((2 : ℂ) ^ m)⁻¹ * ∑ y ∈ Finset.range (2 ^ m), ex v ^ y

lemma ex_pow (v : ℝ) (n : ℕ) : ex v ^ n = ex (n * v) := by
  unfold ex
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma amp_eq_geo (m : ℕ) (φ : ℝ) (x : ℕ) : amp m φ x = geo m (φ - x / 2 ^ m) := by
  unfold amp geo
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ex_pow]
  unfold ex
  congr 1
  push_cast
  ring

lemma norm_ex (v : ℝ) : ‖ex v‖ = 1 := by
  unfold ex
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) = ((2 * Real.pi * v : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ex_eq_one_iff (v : ℝ) : ex v = 1 ↔ ∃ n : ℤ, v = n := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h : (v : ℂ) = n := by
      have := hn
      rw [mul_comm (2 * (Real.pi : ℂ) * Complex.I) (v : ℂ)] at this
      exact mul_right_cancel₀ h2 this
    exact_mod_cast h
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

lemma ex_int (z : ℤ) : ex z = 1 :=
  (ex_eq_one_iff _).2 ⟨z, rfl⟩

lemma ex_add (v w : ℝ) : ex (v + w) = ex v * ex w := by
  unfold ex
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ex_add_int (v : ℝ) (z : ℤ) : ex (v + z) = ex v := by
  rw [ex_add, ex_int, mul_one]

lemma geo_add_int (m : ℕ) (v : ℝ) (z : ℤ) : geo m (v + z) = geo m v := by
  unfold geo
  rw [ex_add_int]

lemma geo_int (m : ℕ) (z : ℤ) : geo m z = 1 := by
  unfold geo
  simp only [ex_int, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  exact inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)

/-- `|e(v) - 1| = 2|sin πv|`. -/
lemma norm_ex_sub_one (v : ℝ) : ‖ex v - 1‖ = 2 * |Real.sin (Real.pi * v)| := by
  unfold ex
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * v)
  rw [show Complex.I * ((2 * Real.pi * v : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) by
    push_cast; ring] at h
  rw [h, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  congr 2
  ring_nf

/-- Jordan's inequality: `|sin πw| ≥ 2|w|` for `|w| ≤ 1/2`. -/
lemma two_abs_le_abs_sin {w : ℝ} (hw : |w| ≤ 1 / 2) : 2 * |w| ≤ |Real.sin (Real.pi * w)| := by
  have hx0 : 0 ≤ Real.pi * |w| := mul_nonneg Real.pi_pos.le (abs_nonneg w)
  have hx1 : Real.pi * |w| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hJ := Real.mul_le_sin hx0 hx1
  have hs : |Real.sin (Real.pi * w)| = Real.sin (Real.pi * |w|) := by
    have h1 : |Real.sin (Real.pi * w)| = |Real.sin (Real.pi * |w|)| := by
      rcases le_or_gt 0 w with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, mul_neg, Real.sin_neg, abs_neg]
    rw [h1, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos]))]
  rw [hs]
  calc 2 * |w| = 2 / Real.pi * (Real.pi * |w|) := by field_simp
    _ ≤ _ := hJ

lemma abs_sin_pi_mul_le (v : ℝ) : |Real.sin (Real.pi * v)| ≤ Real.pi * |v| := by
  calc |Real.sin (Real.pi * v)| ≤ |Real.pi * v| := Real.abs_sin_le_abs
    _ = Real.pi * |v| := by rw [abs_mul, abs_of_pos Real.pi_pos]

lemma ex_ne_one {v : ℝ} (h0 : v ≠ 0) (hv : |v| ≤ 1 / 2) : ex v ≠ 1 := by
  intro h
  have hn := norm_ex_sub_one v
  rw [h, sub_self, norm_zero] at hn
  have hJ := two_abs_le_abs_sin hv
  have : 0 < |v| := abs_pos.2 h0
  linarith

/-- CEMM (5.3): the closed form of the geometric series. -/
lemma geo_closed (m : ℕ) {v : ℝ} (h : ex v ≠ 1) :
    geo m v = ((2 : ℂ) ^ m)⁻¹ * ((1 - ex v ^ 2 ^ m) / (1 - ex v)) := by
  unfold geo
  rw [geom_sum_eq h]
  congr 1
  rw [div_eq_div_iff (sub_ne_zero.2 h) (sub_ne_zero.2 (Ne.symm h))]
  ring

lemma norm_geo_of_ne {m : ℕ} {v : ℝ} (h : ex v ≠ 1) :
    ‖geo m v‖ = ‖ex (2 ^ m * v) - 1‖ / (2 ^ m * ‖ex v - 1‖) := by
  rw [geo_closed m h, norm_mul, norm_div, norm_inv, norm_pow, Complex.norm_two, ex_pow,
    ← norm_neg (1 - ex (_ * v)), ← norm_neg (1 - ex v), neg_sub, neg_sub]
  push_cast
  field_simp

/-- CEMM (C2)–(C3): for `0 < |v| ≤ 1/2`, `|2^{-m} ∑_y e(v)^y| ≤ 1/(2^{m+1}|v|)`. -/
lemma norm_geo_le {m : ℕ} {v : ℝ} (h0 : v ≠ 0) (hv : |v| ≤ 1 / 2) :
    ‖geo m v‖ ≤ 1 / (2 ^ (m + 1) * |v|) := by
  have hne := ex_ne_one h0 hv
  rw [norm_geo_of_ne hne, norm_ex_sub_one v]
  have hnum : ‖ex (2 ^ m * v) - 1‖ ≤ 2 := by
    calc ‖ex (2 ^ m * v) - 1‖ ≤ ‖ex (2 ^ m * v)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_ex, norm_one]; norm_num
  have hJ := two_abs_le_abs_sin hv
  have hpos : 0 < |v| := abs_pos.2 h0
  have h2m : (0 : ℝ) < 2 ^ m := pow_pos two_pos m
  have hsin : 0 < |Real.sin (Real.pi * v)| := by linarith
  rw [div_le_div_iff₀ (mul_pos h2m (by linarith)) (by positivity), pow_succ]
  have e1 := mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 2 ^ m * 2 * |v|)
  have e2 := mul_le_mul_of_nonneg_left hJ (by positivity : (0 : ℝ) ≤ 2 ^ m * 2)
  nlinarith

/-- CEMM (5.4): for `v ≠ 0` with `2^m |v| ≤ 1/2`, `|2^{-m} ∑_y e(v)^y| ≥ 2/π`. -/
lemma norm_geo_ge {m : ℕ} {v : ℝ} (h0 : v ≠ 0) (hv : 2 ^ m * |v| ≤ 1 / 2) :
    2 / Real.pi ≤ ‖geo m v‖ := by
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hpos : 0 < |v| := abs_pos.2 h0
  have hv' : |v| ≤ 1 / 2 := by nlinarith
  have hne := ex_ne_one h0 hv'
  rw [norm_geo_of_ne hne, norm_ex_sub_one, norm_ex_sub_one]
  have hJ := two_abs_le_abs_sin (w := 2 ^ m * v)
    (by rw [abs_mul, abs_of_pos (pow_pos two_pos m)]; exact hv)
  rw [abs_mul, abs_of_pos (pow_pos two_pos m)] at hJ
  have hS := abs_sin_pi_mul_le v
  have hsin : 0 < |Real.sin (Real.pi * v)| := by
    have := two_abs_le_abs_sin hv'
    linarith
  rw [div_le_div_iff₀ Real.pi_pos (by positivity)]
  nlinarith [Real.pi_pos]

/-- The exact case: for integers `0 ≤ a, x < 2^m`, the series for `v = (a - x)/2^m` is `1` when
`x = a` and `0` otherwise. -/
lemma geo_exact (m : ℕ) {a x : ℕ} (ha : a < 2 ^ m) (hx : x < 2 ^ m) :
    geo m (((a : ℝ) - x) / 2 ^ m) = if x = a then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [sub_self, zero_div]
    exact_mod_cast geo_int m 0
  · have hr : ex (((a : ℝ) - x) / 2 ^ m) ≠ 1 := by
      rw [Ne, ex_eq_one_iff]
      rintro ⟨n, hn⟩
      have h2m : (0 : ℝ) < 2 ^ m := pow_pos two_pos m
      have hn' : (a : ℝ) - x = n * 2 ^ m := by
        field_simp at hn
        linarith
      have hz : (a : ℤ) - x = n * 2 ^ m := by exact_mod_cast hn'
      have ha' : (a : ℤ) < 2 ^ m := by exact_mod_cast ha
      have hx' : (x : ℤ) < 2 ^ m := by exact_mod_cast hx
      have hne : (a : ℤ) ≠ x := fun h' => h (by exact_mod_cast h'.symm)
      have h2 : (0 : ℤ) < 2 ^ m := pow_pos two_pos m
      rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
      · nlinarith
      · subst hn0
        apply hne
        linarith
      · nlinarith
    unfold geo
    rw [geom_sum_eq hr, ex_pow]
    have : ((2 ^ m : ℕ) : ℝ) * (((a : ℝ) - x) / 2 ^ m) = ((((a : ℤ) - x : ℤ)) : ℝ) := by
      push_cast
      field_simp
    rw [this, ex_int, sub_self, zero_div, mul_zero]


/-! ## The tail sum (C5)–(C9) -/

/-- The positive side: `1/(4s²) ≤ g(i) - g(i+1)` with `s = k + i` and `g(i) = 1/(2(2(k + i) - 1))`,
which telescopes to `g(0) = 1/(2(2k - 1))`. -/
lemma sum_pos_side (k : ℕ) (hk : 1 ≤ k) (T : Finset ℕ) :
    ∑ i ∈ T, (1 : ℝ) / (4 * ((k : ℝ) + i) ^ 2) ≤ (1 : ℝ) / (2 * (2 * (k : ℝ) - 1)) := by
  set g : ℕ → ℝ := fun i => 1 / (2 * (2 * ((k : ℝ) + i) - 1)) with hg
  obtain ⟨R, hR⟩ : ∃ R, T ⊆ Finset.range R := ⟨T.sup id + 1, fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  calc ∑ i ∈ T, (1 : ℝ) / (4 * ((k : ℝ) + i) ^ 2)
      ≤ ∑ i ∈ Finset.range R, (1 : ℝ) / (4 * ((k : ℝ) + i) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hR fun i _ _ => by positivity
    _ ≤ ∑ i ∈ Finset.range R, (g i - g (i + 1)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hs : (1 : ℝ) ≤ k + i := by
          have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          linarith
        have h1 : (2 : ℝ) * (2 * ((k : ℝ) + i) - 1) ≠ 0 := ne_of_gt (by nlinarith)
        have h2 : (2 : ℝ) * (2 * ((k : ℝ) + ((i + 1 : ℕ) : ℝ)) - 1) ≠ 0 := by
          push_cast
          exact ne_of_gt (by nlinarith)
        have h3 : (4 : ℝ) * ((k : ℝ) + i) ^ 2 - 1 ≠ 0 := ne_of_gt (by nlinarith)
        have e : g i - g (i + 1) = 1 / (4 * ((k : ℝ) + i) ^ 2 - 1) := by
          simp only [hg]
          rw [div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
          push_cast
          ring
        rw [e]
        exact one_div_le_one_div_of_le (by nlinarith) (by linarith)
    _ = g 0 - g R := Finset.sum_range_sub' g R
    _ ≤ g 0 := by
        have : 0 ≤ g R := by
          simp only [hg]
          have : (0 : ℝ) ≤ R := Nat.cast_nonneg R
          apply div_nonneg zero_le_one
          nlinarith
        linarith
    _ = (1 : ℝ) / (2 * (2 * (k : ℝ) - 1)) := by simp [hg]

/-- The negative side: `1/(4(k + 1/2 + i)²) ≤ g(i) - g(i+1)` with `g(i) = 1/(4(k + i))`, which
telescopes to `g(0) = 1/(4k)`. -/
lemma sum_neg_side (k : ℕ) (hk : 1 ≤ k) (T : Finset ℕ) :
    ∑ i ∈ T, (1 : ℝ) / (4 * ((k : ℝ) + 1 / 2 + i) ^ 2) ≤ (1 : ℝ) / (4 * (k : ℝ)) := by
  set g : ℕ → ℝ := fun i => 1 / (4 * ((k : ℝ) + i)) with hg
  obtain ⟨R, hR⟩ : ∃ R, T ⊆ Finset.range R := ⟨T.sup id + 1, fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  calc ∑ i ∈ T, (1 : ℝ) / (4 * ((k : ℝ) + 1 / 2 + i) ^ 2)
      ≤ ∑ i ∈ Finset.range R, (1 : ℝ) / (4 * ((k : ℝ) + 1 / 2 + i) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hR fun i _ _ => by positivity
    _ ≤ ∑ i ∈ Finset.range R, (g i - g (i + 1)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hs : (1 : ℝ) ≤ k + i := by
          have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          linarith
        have h1 : (4 : ℝ) * ((k : ℝ) + i) ≠ 0 := ne_of_gt (by nlinarith)
        have h2 : (4 : ℝ) * ((k : ℝ) + ((i + 1 : ℕ) : ℝ)) ≠ 0 := by
          push_cast
          exact ne_of_gt (by nlinarith)
        have h3 : (4 : ℝ) * (((k : ℝ) + i) * ((k : ℝ) + i + 1)) ≠ 0 := ne_of_gt (by nlinarith)
        have e : g i - g (i + 1) = 1 / (4 * (((k : ℝ) + i) * ((k : ℝ) + i + 1))) := by
          simp only [hg]
          rw [div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
          push_cast
          ring
        rw [e]
        exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    _ = g 0 - g R := Finset.sum_range_sub' g R
    _ ≤ g 0 := by
        have : 0 ≤ g R := by
          simp only [hg]
          have : (0 : ℝ) ≤ R := Nat.cast_nonneg R
          apply div_nonneg zero_le_one
          nlinarith
        linarith
    _ = (1 : ℝ) / (4 * (k : ℝ)) := by simp [hg]

/-- CEMM (C5)–(C9) for `0 < d ≤ 1/2` (CEMM's "WLOG `0 < δ`"). -/
lemma tail_sum_pos {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 2) {k : ℕ} (hk : 1 ≤ k) (S : Finset ℤ) :
    ∑ t ∈ S.filter (fun t : ℤ => (k : ℝ) < |(t : ℝ) + d|), (1 : ℝ) / (4 * ((t : ℝ) + d) ^ 2) <
      (1 : ℝ) / (2 * (k : ℝ) - 1) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set B := S.filter (fun t : ℤ => (k : ℝ) < |(t : ℝ) + d|) with hB
  rw [← Finset.sum_filter_add_sum_filter_not B (fun t : ℤ => 0 ≤ t)]
  -- the positive side: `t ≥ k`
  have hpos : ∑ t ∈ B.filter (fun t : ℤ => 0 ≤ t), (1 : ℝ) / (4 * ((t : ℝ) + d) ^ 2) ≤
      (1 : ℝ) / (2 * (2 * (k : ℝ) - 1)) := by
    have hmem : ∀ t ∈ B.filter (fun t : ℤ => 0 ≤ t), (k : ℤ) ≤ t := by
      intro t ht
      simp only [hB, Finset.mem_filter] at ht
      obtain ⟨⟨_, hlt⟩, h0⟩ := ht
      have h0' : (0 : ℝ) ≤ t := by exact_mod_cast h0
      rw [abs_of_nonneg (by linarith)] at hlt
      have : (k : ℝ) - 1 < t := by linarith
      have : (k : ℤ) - 1 < t := by exact_mod_cast this
      omega
    calc ∑ t ∈ B.filter (fun t : ℤ => 0 ≤ t), (1 : ℝ) / (4 * ((t : ℝ) + d) ^ 2)
        ≤ ∑ t ∈ B.filter (fun t : ℤ => 0 ≤ t),
            (1 : ℝ) / (4 * ((k : ℝ) + ((t - (k : ℤ)).toNat : ℕ)) ^ 2) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hkt := hmem t ht
          have hc : (((t - (k : ℤ)).toNat : ℕ) : ℝ) = (t : ℝ) - k := by
            have : (((t - (k : ℤ)).toNat : ℕ) : ℤ) = t - k := Int.toNat_of_nonneg (by omega)
            exact_mod_cast this
          rw [hc, add_sub_cancel]
          have : (k : ℝ) ≤ t := by exact_mod_cast hkt
          exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
      _ = ∑ i ∈ (B.filter (fun t : ℤ => 0 ≤ t)).image (fun t : ℤ => (t - (k : ℤ)).toNat),
            (1 : ℝ) / (4 * ((k : ℝ) + i) ^ 2) := by
          rw [Finset.sum_image]
          intro t ht t' ht' h
          have := hmem t ht
          have := hmem t' ht'
          simp only at h
          omega
      _ ≤ _ := sum_pos_side k hk _
  -- the negative side: `t ≤ -(k + 1)`
  have hneg : ∑ t ∈ B.filter (fun t : ℤ => ¬ 0 ≤ t), (1 : ℝ) / (4 * ((t : ℝ) + d) ^ 2) ≤
      (1 : ℝ) / (4 * (k : ℝ)) := by
    have hmem : ∀ t ∈ B.filter (fun t : ℤ => ¬ 0 ≤ t), t ≤ -((k : ℤ) + 1) := by
      intro t ht
      simp only [hB, Finset.mem_filter] at ht
      obtain ⟨⟨_, hlt⟩, h0⟩ := ht
      have h0' : (t : ℝ) ≤ -1 := by
        have : t ≤ -1 := by omega
        exact_mod_cast this
      rw [abs_of_neg (by linarith)] at hlt
      have : (t : ℝ) < -k := by linarith
      have : t < -(k : ℤ) := by exact_mod_cast this
      omega
    calc ∑ t ∈ B.filter (fun t : ℤ => ¬ 0 ≤ t), (1 : ℝ) / (4 * ((t : ℝ) + d) ^ 2)
        ≤ ∑ t ∈ B.filter (fun t : ℤ => ¬ 0 ≤ t),
            (1 : ℝ) / (4 * ((k : ℝ) + 1 / 2 + ((-t - ((k : ℤ) + 1)).toNat : ℕ)) ^ 2) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hkt := hmem t ht
          have hc : (((-t - ((k : ℤ) + 1)).toNat : ℕ) : ℝ) = -(t : ℝ) - k - 1 := by
            have : (((-t - ((k : ℤ) + 1)).toNat : ℕ) : ℤ) = -t - (k + 1) :=
              Int.toNat_of_nonneg (by omega)
            have h' : ((((-t - ((k : ℤ) + 1)).toNat : ℕ) : ℤ) : ℝ) =
                (((-t - ((k : ℤ) + 1) : ℤ)) : ℝ) := by
              rw [this]
            push_cast at h'
            linarith
          rw [hc]
          have : (t : ℝ) ≤ -((k : ℝ) + 1) := by exact_mod_cast hkt
          exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
      _ = ∑ i ∈ (B.filter (fun t : ℤ => ¬ 0 ≤ t)).image
              (fun t : ℤ => (-t - ((k : ℤ) + 1)).toNat),
            (1 : ℝ) / (4 * ((k : ℝ) + 1 / 2 + i) ^ 2) := by
          rw [Finset.sum_image]
          intro t ht t' ht' h
          have := hmem t ht
          have := hmem t' ht'
          simp only at h
          omega
      _ ≤ _ := sum_neg_side k hk _
  have hfin : (1 : ℝ) / (2 * (2 * (k : ℝ) - 1)) + 1 / (4 * k) < 1 / (2 * k - 1) := by
    rw [div_add_div _ _ (by nlinarith) (by nlinarith), div_lt_div_iff₀ (by nlinarith)
      (by nlinarith)]
    nlinarith
  linarith

/-- CEMM (C5)–(C9) for `0 < |c| ≤ 1/2`, over any finite set of integers. -/
lemma tail_sum {c : ℝ} (hc0 : c ≠ 0) (hc : |c| ≤ 1 / 2) {k : ℕ} (hk : 1 ≤ k) (S : Finset ℤ) :
    ∑ t ∈ S.filter (fun t : ℤ => (k : ℝ) < |(t : ℝ) + c|), (1 : ℝ) / (4 * ((t : ℝ) + c) ^ 2) <
      (1 : ℝ) / (2 * (k : ℝ) - 1) := by
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · -- reflect `t ↦ -t`
    have hd0 : 0 < -c := by linarith
    have hd : -c ≤ 1 / 2 := by rw [abs_of_neg hneg] at hc; exact hc
    have h := tail_sum_pos hd0 hd hk (S.map (Equiv.neg ℤ).toEmbedding)
    rw [Finset.sum_filter, Finset.sum_map] at h
    rw [Finset.sum_filter]
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun t _ => ?_) h
    simp only [Equiv.toEmbedding_apply, Equiv.neg_apply, Int.cast_neg]
    rw [show -(t : ℝ) + -c = -((t : ℝ) + c) by ring, abs_neg, neg_sq]
  · exact tail_sum_pos hpos (by rwa [abs_of_pos hpos] at hc) hk S

end

end QCertBench.QPE
