import QCertBench.JACOBIANGER.Statement

/-!
# JACOBIANGER: the function `r(t, ε)` of GSLW (52) and Lemma 59

* `def52 : Def52`: `(t/ρ)^ρ` is strictly decreasing on `[t, ∞)` (`strictAntiOn_rpow`), equals
  `1` at `ρ = t` and is at most `e^{−ρ}` for `ρ ≥ et`, so (52) has exactly one solution
  (intermediate value theorem); `r t ε` is it (`r_spec`); `le_r`, `r_le`, `r_lt` compare with it.
* `lemma59 : Lemma59`: GSLW's proof. `(t/ρ)^ρ = e^{−ρ ln(ρ/t)}` turns (52) into
  `x ln x = c` with `x = ρ/t`, `c = ln(1/ε)/t` (58); (59) is `xlog_lower`, `xlog_upper`; (57), (60)
  and (61) with `c = 1/(1+e)`, `C = 4`; the last display with strict inequality.
-/

namespace QCertBench.JACOBIANGER
open Real Filter Topology

/-- `(t/ρ)^ρ` is strictly decreasing on `[t, ∞)` for `t > 0`. -/
theorem strictAntiOn_rpow {t : ℝ} (ht : 0 < t) :
    StrictAntiOn (fun ρ : ℝ => (t / ρ) ^ ρ) (Set.Ici t) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  have ha0 : 0 < a := ht.trans_le ha
  have hb0 : 0 < b := ha0.trans hab
  have h1 : (t / b) ^ b < (t / a) ^ b :=
    Real.rpow_lt_rpow (by positivity) (div_lt_div_of_pos_left ht ha0 hab) hb0
  have h2 : (t / a) ^ b ≤ (t / a) ^ a :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) (by rw [div_le_one ha0]; exact ha) hab.le
  exact h1.trans_le h2

theorem rpow_self_div_self {t : ℝ} (ht : 0 < t) : (t / t) ^ t = 1 := by
  rw [div_self ht.ne', Real.one_rpow]

/-- `(t/ρ)^ρ ≤ e^{−ρ}` once `ρ ≥ e t`. -/
theorem rpow_le_exp_neg {t ρ : ℝ} (ht : 0 < t) (hρ : exp 1 * t ≤ ρ) : (t / ρ) ^ ρ ≤ exp (-ρ) := by
  have hρ0 : 0 < ρ := (by positivity : 0 < exp 1 * t).trans_le hρ
  have hb : t / ρ ≤ exp (-1) := by
    rw [div_le_iff₀ hρ0, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (exp_pos 1)]
    linarith
  calc (t / ρ) ^ ρ ≤ exp (-1) ^ ρ := Real.rpow_le_rpow (by positivity) hb hρ0.le
    _ = exp (-ρ) := by rw [← Real.exp_mul]; ring_nf

theorem tendsto_rpow {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ρ : ℝ => (t / ρ) ^ ρ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    Real.tendsto_exp_neg_atTop_nhds_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with ρ hρ
    exact Real.rpow_nonneg (by positivity) _
  · filter_upwards [eventually_ge_atTop (exp 1 * t)] with ρ hρ
    exact rpow_le_exp_neg ht hρ

/-- (52) has a solution. -/
theorem exists_sol {t ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ ρ : ℝ, t < ρ ∧ (t / ρ) ^ ρ = ε := by
  set R : ℝ := exp 1 * t + |log ε| + 1 with hR
  have htR : t ≤ R := by
    have : t ≤ exp 1 * t := by nlinarith [Real.add_one_le_exp 1]
    rw [hR]; linarith [abs_nonneg (log ε)]
  have hcont : ContinuousOn (fun ρ : ℝ => (t / ρ) ^ ρ) (Set.Icc t R) := by
    refine ContinuousOn.rpow ?_ continuousOn_id fun x hx => Or.inr (ht.trans_le hx.1)
    exact continuousOn_const.div continuousOn_id fun x hx => (ht.trans_le hx.1).ne'
  have hRε : (t / R) ^ R ≤ ε := by
    refine (rpow_le_exp_neg ht (by rw [hR]; linarith [abs_nonneg (log ε)])).trans ?_
    rw [← Real.exp_log hε0, Real.exp_le_exp, hR]
    linarith [neg_abs_le (log ε), (by positivity : 0 ≤ exp 1 * t)]
  obtain ⟨ρ, ⟨hρ1, hρ2⟩, hρ⟩ := intermediate_value_Icc' htR hcont
    ⟨hRε, by show ε ≤ (t / t) ^ t; rw [rpow_self_div_self ht]; exact hε1.le⟩
  refine ⟨ρ, lt_of_le_of_ne hρ1 ?_, hρ⟩
  rintro rfl
  change (t / t) ^ t = ε at hρ
  rw [rpow_self_div_self ht] at hρ
  exact hε1.ne' hρ

theorem r_spec {t ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε < 1) :
    t < r t ε ∧ (t / r t ε) ^ r t ε = ε :=
  Classical.epsilon_spec (exists_sol ht hε0 hε1)

theorem le_r {t ε ρ : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε < 1) (hρ : t ≤ ρ)
    (h : ε ≤ (t / ρ) ^ ρ) : ρ ≤ r t ε := by
  obtain ⟨h1, h2⟩ := r_spec ht hε0 hε1
  by_contra hlt
  push Not at hlt
  have := strictAntiOn_rpow ht (Set.mem_Ici.mpr h1.le) (Set.mem_Ici.mpr hρ) hlt
  simp only at this
  linarith

theorem r_le {t ε ρ : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε < 1) (hρ : t ≤ ρ)
    (h : (t / ρ) ^ ρ ≤ ε) : r t ε ≤ ρ := by
  obtain ⟨h1, h2⟩ := r_spec ht hε0 hε1
  by_contra hlt
  push Not at hlt
  have := strictAntiOn_rpow ht (Set.mem_Ici.mpr hρ) (Set.mem_Ici.mpr h1.le) hlt
  simp only at this
  linarith

theorem r_lt {t ε ρ : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε < 1) (hρ : t ≤ ρ)
    (h : (t / ρ) ^ ρ < ε) : r t ε < ρ := by
  obtain ⟨h1, h2⟩ := r_spec ht hε0 hε1
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hlt | heq
  · have := strictAntiOn_rpow ht (Set.mem_Ici.mpr hρ) (Set.mem_Ici.mpr h1.le) hlt
    simp only at this
    linarith
  · rw [heq] at h; linarith

theorem def52 : Def52 := by
  intro t ε ht hε0 hε1
  refine ⟨?_, r_spec ht hε0 hε1, strictAntiOn_rpow ht, tendsto_rpow ht,
    fun ρ₁ ρ₂ h1 h2 h3 h4 => ⟨le_r ht hε0 hε1 h1 h3, r_le ht hε0 hε1 h2 h4⟩⟩
  obtain ⟨ρ, hρ⟩ := exists_sol ht hε0 hε1
  refine ⟨ρ, hρ, fun σ hσ => ?_⟩
  have := (strictAntiOn_rpow ht).injOn (Set.mem_Ici.mpr hσ.1.le) (Set.mem_Ici.mpr hρ.1.le)
  exact this (hσ.2.trans hρ.2.symm)

/-- `(t/ρ)^ρ = e^{−ρ ln(ρ/t)}`. -/
theorem rpow_eq_exp {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    (t / ρ) ^ ρ = exp (-(ρ * log (ρ / t))) := by
  rw [Real.rpow_def_of_pos (by positivity), Real.log_div ht.ne' hρ.ne', Real.log_div hρ.ne' ht.ne']
  ring_nf

theorem eps_eq_exp {ε : ℝ} (hε : 0 < ε) : ε = exp (-log (1 / ε)) := by
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]

theorem le_rpow_iff {t ε ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) (hε : 0 < ε) :
    ε ≤ (t / ρ) ^ ρ ↔ ρ * log (ρ / t) ≤ log (1 / ε) := by
  rw [rpow_eq_exp ht hρ]
  conv_lhs => rw [eps_eq_exp hε]
  rw [Real.exp_le_exp]; constructor <;> intro h <;> linarith

theorem rpow_le_iff {t ε ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) (hε : 0 < ε) :
    (t / ρ) ^ ρ ≤ ε ↔ log (1 / ε) ≤ ρ * log (ρ / t) := by
  rw [rpow_eq_exp ht hρ]
  conv_lhs => rw [eps_eq_exp hε]
  rw [Real.exp_le_exp]; constructor <;> intro h <;> linarith

theorem log_le_div_e {y : ℝ} (hy : 0 < y) : log y ≤ y / exp 1 := by
  have := Real.log_le_sub_one_of_pos (by positivity : 0 < y / exp 1)
  rw [Real.log_div hy.ne' (exp_pos 1).ne', Real.log_exp] at this
  linarith

theorem one_le_log_of_e_le {c : ℝ} (hc : exp 1 ≤ c) : 1 ≤ log c := by
  rw [← Real.log_exp 1]; exact Real.log_le_log (exp_pos 1) hc

theorem xlog_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : a * log a ≤ b * log b :=
  mul_le_mul hab (Real.log_le_log (by linarith) hab) (Real.log_nonneg ha) (by linarith)

theorem log_e_add_le {c : ℝ} (hc : exp 1 ≤ c) : log (exp 1 + c) ≤ c := by
  have he := Real.exp_one_gt_d9
  have h1 : log (exp 1 + c) ≤ (exp 1 + c) / exp 1 := log_le_div_e (by linarith [exp_pos 1])
  have : (exp 1 + c) / exp 1 ≤ c := by
    rw [div_le_iff₀ (exp_pos 1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (by linarith : (0 : ℝ) ≤ exp 1 - 1)]
  linarith

/-- GSLW (59), lower half: for `c ≥ e`, `x₁ = c/ln(e + c) ≥ 1` and `x₁ ln x₁ ≤ c`. -/
theorem xlog_lower {c : ℝ} (hc : exp 1 ≤ c) :
    1 ≤ c / log (exp 1 + c) ∧ c / log (exp 1 + c) * log (c / log (exp 1 + c)) ≤ c := by
  have he := Real.exp_one_gt_d9
  have hc0 : 0 < c := by linarith
  have hl1 : 1 ≤ log c := one_le_log_of_e_le hc
  have hlec : log c ≤ log (exp 1 + c) := Real.log_le_log hc0 (by linarith)
  have hlp : 0 < log (exp 1 + c) := by linarith
  have hx1 : 1 ≤ c / log (exp 1 + c) := by rw [le_div_iff₀ hlp]; linarith [log_e_add_le hc]
  have hxle : c / log (exp 1 + c) ≤ c / log c :=
    div_le_div_of_nonneg_left hc0.le (by linarith) hlec
  have hB : c / log c * log (c / log c) ≤ c := by
    rw [Real.log_div hc0.ne' (by linarith : log c ≠ 0), div_mul_eq_mul_div,
      div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hc0.le (Real.log_nonneg hl1)]
  exact ⟨hx1, (xlog_mono hx1 hxle).trans hB⟩

/-- GSLW (59), upper half: for `c ≥ e`, `x₂ = 4c/ln(e + c) ≥ 1` and `x₂ ln x₂ ≥ c`, through
`B = (5/3)(e + c)/ln(e + c)`. -/
theorem xlog_upper {c : ℝ} (hc : exp 1 ≤ c) :
    1 ≤ 4 * c / log (exp 1 + c) ∧
      c ≤ 4 * c / log (exp 1 + c) * log (4 * c / log (exp 1 + c)) := by
  have he := Real.exp_one_gt_d9
  have hc0 : 0 < c := by linarith
  set y := exp 1 + c with hy
  have hy0 : 0 < y := by positivity
  have hl1 : 1 ≤ log y := one_le_log_of_e_le (by linarith)
  set ℓ := log y with hℓ
  have hℓy : ℓ ≤ y - 1 := Real.log_le_sub_one_of_pos hy0
  set B := 5 / 3 * y / ℓ with hB
  have hB1 : 1 ≤ B := by rw [hB, le_div_iff₀ (by linarith)]; linarith
  have hBx : B ≤ 4 * c / ℓ := div_le_div_of_nonneg_right (by rw [hy]; linarith) (by linarith)
  have hlogB : log B = log (5 / 3) + ℓ - log ℓ := by
    rw [hB, Real.log_div (by positivity) (by linarith), Real.log_mul (by norm_num) hy0.ne']
  have h53 : 0 < log (5 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlℓ : log ℓ ≤ ℓ / exp 1 := log_le_div_e (by linarith)
  have hcB : c < B * log B := by
    have h1 : B * (ℓ - log ℓ) ≤ B * log B := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); rw [hlogB]; linarith
    have h2 : B * (ℓ - log ℓ) = 5 / 3 * y * (1 - log ℓ / ℓ) := by
      rw [hB]; field_simp
    have h3 : log ℓ / ℓ ≤ 1 / exp 1 := by
      rw [div_le_iff₀ (by linarith), div_mul_eq_mul_div, one_mul]; exact hlℓ
    have h4 : (1 : ℝ) / exp 1 < 2 / 5 := by
      rw [div_lt_div_iff₀ (exp_pos 1) (by norm_num)]; linarith
    nlinarith
  exact ⟨hB1.trans hBx, hcB.le.trans (xlog_mono hB1 hBx)⟩

theorem lemma59 : Lemma59 := by
  have he := Real.exp_one_gt_d9
  have he' := Real.exp_one_lt_d9
  have hL : ∀ ε : ℝ, 0 < ε → ε < 1 → 0 < log (1 / ε) := fun ε h0 h1 =>
    Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  -- (57)
  have h57 : ∀ t ε : ℝ, 0 < t → 0 < ε → ε < 1 → log (1 / ε) / exp 1 ≤ t →
      r t ε ≤ exp 1 * t := by
    intro t ε ht hε0 hε1 hle
    refine r_le ht hε0 hε1 (by nlinarith) ((rpow_le_iff ht (by positivity) hε0).mpr ?_)
    rw [mul_div_assoc, div_self ht.ne', mul_one, Real.log_exp, mul_one]
    rwa [div_le_iff₀ (exp_pos 1), mul_comm] at hle
  -- (60)
  have h60 : ∀ t ε : ℝ, 0 < t → 0 < ε → ε < 1 → t ≤ log (1 / ε) / exp 1 →
      log (1 / ε) / log (exp 1 + log (1 / ε) / t) ≤ r t ε ∧
        r t ε ≤ 4 * log (1 / ε) / log (exp 1 + log (1 / ε) / t) := by
    intro t ε ht hε0 hε1 hle
    set L := log (1 / ε) with hLdef
    have hL0 : 0 < L := hL ε hε0 hε1
    set c := L / t with hc
    have hce : exp 1 ≤ c := by
      rw [hc, le_div_iff₀ ht]; rw [le_div_iff₀ (exp_pos 1)] at hle; linarith
    have hLc : L = t * c := by rw [hc]; field_simp
    obtain ⟨hx1, hx1l⟩ := xlog_lower hce
    obtain ⟨hx2, hx2l⟩ := xlog_upper hce
    have hlp : 0 < log (exp 1 + c) := by
      linarith [one_le_log_of_e_le (by linarith : exp 1 ≤ exp 1 + c)]
    constructor
    · have hρ : L / log (exp 1 + c) = t * (c / log (exp 1 + c)) := by rw [hLc]; ring
      rw [hρ]
      refine le_r ht hε0 hε1 (by nlinarith) ((le_rpow_iff ht (by positivity) hε0).mpr ?_)
      rw [mul_div_cancel_left₀ _ ht.ne', ← hLdef, hLc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hx1l ht.le
    · have hρ : 4 * L / log (exp 1 + c) = t * (4 * c / log (exp 1 + c)) := by rw [hLc]; ring
      rw [hρ]
      refine r_le ht hε0 hε1 (by nlinarith) ((rpow_le_iff ht (by positivity) hε0).mpr ?_)
      rw [mul_div_cancel_left₀ _ ht.ne', ← hLdef, hLc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hx2l ht.le
  refine ⟨h57, h60, ⟨1 / (1 + exp 1), 4, by positivity, by norm_num, ?_⟩, ?_⟩
  · intro t ε ht hε0 hε1
    set L := log (1 / ε) with hLdef
    have hL0 : 0 < L := hL ε hε0 hε1
    have hlog1 : 1 ≤ log (exp 1 + L / t) :=
      one_le_log_of_e_le (by linarith [div_pos hL0 ht])
    have hq0 : 0 ≤ L / log (exp 1 + L / t) := by positivity
    have hqL : L / log (exp 1 + L / t) ≤ L := div_le_self hL0.le hlog1
    have hrt := (r_spec ht hε0 hε1).1
    rcases le_total (L / exp 1) t with hcase | hcase
    · have hr := h57 t ε ht hε0 hε1 hcase
      have hLe : L ≤ exp 1 * t := by rwa [div_le_iff₀ (exp_pos 1), mul_comm] at hcase
      constructor
      · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; nlinarith
      · nlinarith
    · obtain ⟨hr1, hr2⟩ := h60 t ε ht hε0 hε1 hcase
      constructor
      · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; nlinarith
      · rw [mul_div_assoc] at hr2; nlinarith
  · intro t ε q ht hε0 hε1 hq
    set L := log (1 / ε) with hLdef
    have hL0 : 0 < L := hL ε hε0 hε1
    have heq : 1 ≤ exp q := Real.one_le_exp hq.le
    have hLq : 0 < L / q := div_pos hL0 hq
    set ρ := exp q * t + L / q with hρ
    have hρ0 : 0 < ρ := by positivity
    refine r_lt ht hε0 hε1 (by nlinarith) ?_
    have hb : t / ρ < exp (-q) := by
      rw [div_lt_iff₀ hρ0, hρ, mul_add, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, one_mul]
      linarith [mul_pos (exp_pos (-q)) hLq]
    calc (t / ρ) ^ ρ < exp (-q) ^ ρ := Real.rpow_lt_rpow (by positivity) hb hρ0
      _ = exp (-(q * exp q * t) - L) := by
        rw [← Real.exp_mul, hρ]; congr 1; field_simp; ring
      _ < exp (-L) := Real.exp_lt_exp.mpr (by nlinarith [mul_pos (mul_pos hq (exp_pos q)) ht])
      _ = ε := (eps_eq_exp hε0).symm

end QCertBench.JACOBIANGER

