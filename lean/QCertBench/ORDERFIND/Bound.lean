import QCertBench.ORDERFIND.Fractions

/-!
# ORDERFIND: the per-state bound `1/3r²` (route change, `ITEM.md` R3)

Shor turns the sum (5.7) into an integral. Here the sum is kept and bounded exactly:
* `sin y ≥ (sin Y / Y) y` for `0 ≤ y ≤ Y ≤ π` (concavity of `sin`, `sin_ge_chord`);
* `‖∑_{j<m} e^{ijθ}‖ = |sin(mθ/2)| / |sin(θ/2)| ≥ m sin Y / Y` when `m|θ|/2 ≤ Y ≤ π` and
  `|θ| < π` (`norm_geom_ge`);
* with `m = ⌊(q−k−1)/r⌋ + 1`, `q − r ≤ mr ≤ q + r` (`m_bounds`), `|{rc}_q| ≤ r/2` and
  `Y = (π/2)(1 + ε)`, `ε = r/q`: `P ≥ ((m/q)·(sin Y/Y))² ≥ (1/r²)·((1 − ε) cos(πε/2)/((π/2)(1 + ε)))²`,
  which tends to Shor's `4/(π²r²)`;
* since `r < n` and `q ≥ n²`, `ε ≤ 1/32` for `n ≥ 32`, and then `m/q ≥ 0.96/r` and
  `sin Y/Y ≥ 0.61`, so `P ≥ (0.58/r)² ≥ 1/3r²` (`perState_bound`). So the threshold in `LargeN` is
  `N₀ = 32`.
-/

namespace QCertBench.ORDERFIND

open QCertBench.CIRCUIT QCertBench.MODEXP

noncomputable section

/-- The chord below `sin` on `[0, π]`. -/
theorem sin_ge_chord {y Y : ℝ} (hy : 0 ≤ y) (hyY : y ≤ Y) (hY : Y ≤ Real.pi) (hY0 : 0 < Y) :
    Real.sin Y / Y * y ≤ Real.sin y := by
  have hc := strictConcaveOn_sin_Icc.concaveOn
  have h0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hYm : Y ∈ Set.Icc 0 Real.pi := ⟨hY0.le, hY⟩
  have := hc.2 h0 hYm (show (0 : ℝ) ≤ 1 - y / Y by rw [sub_nonneg, div_le_one hY0]; exact hyY)
    (div_nonneg hy hY0.le) (show (1 - y / Y) + y / Y = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at this
  rw [show y / Y * Y = y by field_simp] at this
  linarith [show Real.sin Y / Y * y = y / Y * Real.sin Y by ring]

/-- **The geometric sum, bounded below.** -/
theorem norm_geom_ge (m : ℕ) (θ Y : ℝ) (hY0 : 0 < Y) (hYπ : Y ≤ Real.pi)
    (hθ : |θ| < Real.pi) (hmθ : m * |θ| / 2 ≤ Y) :
    (m : ℝ) * (Real.sin Y / Y) ≤
      ‖∑ j ∈ Finset.range m, Complex.exp (Complex.I * ((j : ℝ) * θ : ℝ))‖ := by
  have hsinY : Real.sin Y / Y ≤ 1 := by
    rw [div_le_one hY0]; exact (Real.sin_lt hY0).le
  by_cases h0 : θ = 0
  · subst h0
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · set w : ℂ := Complex.exp (Complex.I * θ)
    have hpow : ∀ j : ℕ, Complex.exp (Complex.I * ((j : ℝ) * θ : ℝ)) = w ^ j := by
      intro j
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have habsθ : 0 < |θ| := abs_pos.2 h0
    have hsin2 : 0 < |Real.sin (θ / 2)| := by
      rw [abs_pos]
      intro hs
      have hθ2 : |θ / 2| < Real.pi := by rw [abs_div]; norm_num; linarith
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hs
      have : (k : ℝ) = 0 := by
        have hb : |(k : ℝ) * Real.pi| < Real.pi := by rw [hk]; exact hθ2
        rw [abs_mul, abs_of_pos Real.pi_pos] at hb
        have : |(k : ℝ)| < 1 := by
          by_contra hc; nlinarith [Real.pi_pos, not_lt.1 hc]
        have : |k| < 1 := by exact_mod_cast this
        have := abs_lt.1 this
        have : k = 0 := by omega
        exact_mod_cast this
      rw [this, zero_mul] at hk
      exact h0 (by linarith)
    have hw1 : w ≠ 1 := by
      intro hw
      have := Complex.norm_exp_I_mul_ofReal_sub_one θ
      rw [show Complex.exp (Complex.I * θ) = w from rfl, hw, sub_self, norm_zero, norm_mul] at this
      simp only [Real.norm_eq_abs, abs_two] at this
      linarith
    simp only [hpow]
    rw [geom_sum_eq hw1, norm_div, ← Complex.exp_nat_mul,
      show (m : ℂ) * (Complex.I * θ) = Complex.I * ((m * θ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal_sub_one, Complex.norm_exp_I_mul_ofReal_sub_one,
      norm_mul, norm_mul]
    simp only [Real.norm_eq_abs, abs_two]
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    -- `|sin(mθ/2)| = sin(m|θ|/2)` and the chord
    have hy0 : 0 ≤ (m : ℝ) * |θ| / 2 := by positivity
    have hyπ : (m : ℝ) * |θ| / 2 ≤ Real.pi := hmθ.trans hYπ
    have hS := Real.sin_nonneg_of_nonneg_of_le_pi hy0 hyπ
    have habs : |Real.sin ((m : ℝ) * θ / 2)| = Real.sin ((m : ℝ) * |θ| / 2) := by
      rcases le_or_gt 0 θ with h1 | h1
      · rw [abs_of_nonneg h1] at hS ⊢; exact abs_of_nonneg hS
      · rw [abs_of_neg h1] at hS ⊢
        rw [show (m : ℝ) * θ / 2 = -((m : ℝ) * -θ / 2) by ring, Real.sin_neg, abs_neg,
          abs_of_nonneg hS]
    rw [habs, le_div_iff₀ hsin2]
    have hchord := sin_ge_chord hy0 hmθ hYπ hY0
    have hs2 : |Real.sin (θ / 2)| ≤ |θ| / 2 := by
      have := Real.abs_sin_le_abs (x := θ / 2)
      rwa [abs_div, abs_two] at this
    have hpos : 0 ≤ (m : ℝ) * (Real.sin Y / Y) := by
      have : 0 ≤ Real.sin Y := Real.sin_nonneg_of_nonneg_of_le_pi hY0.le hYπ
      positivity
    calc (m : ℝ) * (Real.sin Y / Y) * |Real.sin (θ / 2)|
        ≤ (m : ℝ) * (Real.sin Y / Y) * (|θ| / 2) := mul_le_mul_of_nonneg_left hs2 hpos
      _ = Real.sin Y / Y * ((m : ℝ) * |θ| / 2) := by ring
      _ ≤ Real.sin ((m : ℝ) * |θ| / 2) := hchord

/-- `m = ⌊(q−k−1)/r⌋ + 1` satisfies `q − r ≤ m r ≤ q + r`. -/
theorem m_bounds (q r k : ℕ) (hr : 0 < r) (hk : k < r) (hkq : k < q) :
    q - r ≤ ((q - k - 1) / r + 1) * r ∧ ((q - k - 1) / r + 1) * r ≤ q + r := by
  have h1 := Nat.div_mul_le_self (q - k - 1) r
  have h2 := Nat.lt_div_mul_add (a := q - k - 1) hr
  have e : ((q - k - 1) / r + 1) * r = (q - k - 1) / r * r + r := by ring
  rw [e]
  constructor <;> omega

/-- **The per-state bound** `1/3r²`, for `n ≥ 32`. -/
theorem perState_bound (ℓ L : ℕ) (N : Qubits ℓ) (x b : ℕ) (hS : InSetting ℓ L N x b)
    (h32 : 32 ≤ toNat N) (c : Qubits L) (k : ℕ) (hk : k < ord (toNat N) x)
    (hs : |symRes (2 ^ L) ((ord (toNat N) x * toNat c : ℕ) : ℤ)| * 2 ≤ ord (toNat N) x) :
    1 / (3 * (ord (toNat N) x : ℝ) ^ 2) ≤ outcomeProb ℓ L N x b c (bits ℓ (x ^ k % toNat N)) := by
  obtain ⟨hN, hxb, hq1, hq2⟩ := hS
  obtain ⟨hr, hrn, -, -⟩ := ord_facts (toNat N) x b hN hxb
  have hrq : ord (toNat N) x < 2 ^ L :=
    lt_of_lt_of_le hrn (le_trans (Nat.le_self_pow (by norm_num) _) hq1)
  rw [prob_57 N x b hN hxb hr hrq.le c k hk]
  set r := ord (toNat N) x with hr_def
  set n := toNat N with hn_def
  set s := symRes (2 ^ L) ((r * toNat c : ℕ) : ℤ) with hs_def
  set m := (2 ^ L - k - 1) / r + 1 with hm_def
  have hmb := m_bounds (2 ^ L) r k hr hk (by omega)
  set q : ℝ := ((2 ^ L : ℕ) : ℝ) with hq_def
  have hqpos : 0 < q := by positivity
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hn32 : (32 : ℝ) ≤ n := by exact_mod_cast h32
  have hrn' : (r : ℝ) < n := by exact_mod_cast hrn
  have hq1' : (n : ℝ) ^ 2 ≤ q := by rw [hq_def]; exact_mod_cast hq1
  have h32r : 32 * (r : ℝ) ≤ q := by
    have := mul_le_mul hn32 hrn'.le (by positivity) (by positivity)
    nlinarith [show (n : ℝ) * n = (n : ℝ) ^ 2 by ring]
  set θ : ℝ := 2 * Real.pi * s / q with hθ
  have hterm : ∀ j : ℕ, ePhase (2 ^ L) (j * s) =
      Complex.exp (Complex.I * ((j : ℝ) * θ : ℝ)) := by
    intro j; rw [ePhase]; congr 1; rw [hθ, hq_def]; push_cast; ring
  simp only [hterm]
  set ε : ℝ := r / q with hε
  have hεle : ε ≤ 1 / 32 := by rw [hε, div_le_div_iff₀ hqpos (by norm_num)]; linarith
  have hε0 : 0 ≤ ε := by positivity
  set Y : ℝ := Real.pi / 2 * (1 + ε) with hY
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hsR : |(s : ℝ)| * 2 ≤ r := by exact_mod_cast hs
  have hθabs : |θ| = 2 * Real.pi * |(s : ℝ)| / q := by
    rw [hθ, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      abs_of_pos hqpos]
  have hθle : |θ| ≤ Real.pi * ε := by
    have hps := mul_le_mul_of_nonneg_left hsR hpi0.le
    calc |θ| = 2 * Real.pi * |(s : ℝ)| / q := hθabs
      _ ≤ Real.pi * r / q := by
        apply div_le_div_of_nonneg_right _ hqpos.le; linarith
      _ = Real.pi * ε := by rw [hε]; ring
  have hθπ : |θ| < Real.pi := by
    have : Real.pi * ε < Real.pi := mul_lt_of_lt_one_right hpi0 (by linarith)
    linarith
  have hmR : (m : ℝ) * r ≤ q + r := by
    have := hmb.2; rw [hq_def]; exact_mod_cast this
  have hmθ : (m : ℝ) * |θ| / 2 ≤ Y := by
    rw [hθabs, hY, hε]
    have hm0 : (0 : ℝ) ≤ m := by positivity
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : (m : ℝ) * (2 * Real.pi * |(s : ℝ)| / q) ≤ (m : ℝ) * (Real.pi * r / q) := by
      apply mul_le_mul_of_nonneg_left _ hm0
      rw [div_le_div_iff_of_pos_right hqpos]; nlinarith
    calc (m : ℝ) * (2 * Real.pi * |(s : ℝ)| / q) ≤ (m : ℝ) * (Real.pi * r / q) := this
      _ = Real.pi * ((m : ℝ) * r) / q := by ring
      _ ≤ Real.pi * (q + r) / q := by
        apply div_le_div_of_nonneg_right _ hqpos.le
        exact mul_le_mul_of_nonneg_left hmR hpi0.le
      _ = Real.pi / 2 * (1 + r / q) * 2 := by field_simp
  have hY0 : 0 < Y := by positivity
  have hYπ : Y ≤ Real.pi := by
    have h2 : 1 + ε ≤ 2 := by linarith
    calc Y = Real.pi / 2 * (1 + ε) := hY
      _ ≤ Real.pi / 2 * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Real.pi := by ring
  have hgeom := norm_geom_ge m θ Y hY0 hYπ hθπ hmθ
  have hsinY : Real.sin Y = Real.cos (Real.pi * ε / 2) := by
    rw [hY, show Real.pi / 2 * (1 + ε) = Real.pi * ε / 2 + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two]
  have hcos : (0.998 : ℝ) ≤ Real.cos (Real.pi * ε / 2) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := Real.pi * ε / 2)
    have hpe : Real.pi * ε ≤ 3.15 * (1 / 32) := mul_le_mul hpi.le hεle hε0 (by norm_num)
    have hx : Real.pi * ε / 2 ≤ 0.05 := by linarith
    have hx0 : 0 ≤ Real.pi * ε / 2 := by positivity
    have hsq : (Real.pi * ε / 2) ^ 2 ≤ (0.05 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx 2
    linarith
  have hYle : Y ≤ 1.63 := by
    have h1 : Real.pi / 2 * (1 + ε) ≤ 3.15 / 2 * (1 + 1 / 32) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    rw [hY]; linarith [show (3.15 : ℝ) / 2 * (1 + 1 / 32) ≤ 1.63 by norm_num]
  have hratio : (0.61 : ℝ) ≤ Real.sin Y / Y := by
    rw [hsinY, le_div_iff₀ hY0]; linarith
  have hmlow : q - r ≤ (m : ℝ) * r := by
    have h := hmb.1
    have hc : ((2 ^ L - r : ℕ) : ℝ) = q - r := by rw [hq_def, Nat.cast_sub hrq.le]
    rw [← hc]; exact_mod_cast h
  have hmq : (0.96 : ℝ) / r ≤ (m : ℝ) / q := by
    rw [div_le_div_iff₀ hrR hqpos]; linarith
  have hnorm : ‖((2 ^ L : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
      Complex.exp (Complex.I * ((j : ℝ) * θ : ℝ))‖ =
      q⁻¹ * ‖∑ j ∈ Finset.range m, Complex.exp (Complex.I * ((j : ℝ) * θ : ℝ))‖ := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
  rw [hnorm]
  have hB : (0.58 : ℝ) / r ≤ q⁻¹ * ‖∑ j ∈ Finset.range m,
      Complex.exp (Complex.I * ((j : ℝ) * θ : ℝ))‖ := by
    have h1 : q⁻¹ * ((m : ℝ) * (Real.sin Y / Y)) ≤ q⁻¹ * ‖∑ j ∈ Finset.range m,
        Complex.exp (Complex.I * ((j : ℝ) * θ : ℝ))‖ :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    have h2 : (0.58 : ℝ) / r ≤ q⁻¹ * ((m : ℝ) * (Real.sin Y / Y)) := by
      rw [show q⁻¹ * ((m : ℝ) * (Real.sin Y / Y)) = (m : ℝ) / q * (Real.sin Y / Y) by
        field_simp]
      calc (0.58 : ℝ) / r ≤ 0.96 / r * 0.61 := by
            rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hrR]; norm_num
        _ ≤ (m : ℝ) / q * (Real.sin Y / Y) :=
            mul_le_mul hmq hratio (by norm_num) (by positivity)
    linarith
  have hB0 : (0 : ℝ) ≤ 0.58 / r := by positivity
  have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  calc 1 / (3 * (r : ℝ) ^ 2) = (1 / 3) / (r : ℝ) ^ 2 := by ring
    _ ≤ 0.3364 / (r : ℝ) ^ 2 := div_le_div_of_nonneg_right (by norm_num) hr2.le
    _ = ((0.58 : ℝ) / r) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ hB0 hB 2

end

end QCertBench.ORDERFIND
