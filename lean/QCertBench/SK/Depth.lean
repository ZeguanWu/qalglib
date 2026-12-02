import QCertBench.SK.Recursion

/-!
# SK: the depth (7) and the length (8)

With `a = ϵ₀ c²_approx < 1`, `L = ln(1/a) > 0` and `r = ln(1/ϵc²)/L`, DN05 (4) gives
`ϵ_n = c⁻² a^{(3/2)ⁿ}`. The depth `n = ⌈ln r / ln(3/2)⌉` of (7) has `(3/2)ⁿ ≥ r`, so
`ϵ_n ≤ c⁻² a^r = ϵ` (when `ϵ < ϵ₀`; otherwise `ϵ_n ≤ ϵ₀ ≤ ϵ`). And `(3/2)ⁿ < (3/2)|r|` when
`n > 0`, with `|r| ≤ K₁ ln(1/ϵ)` for `ϵ ≤ 1/2`, so `5ⁿ = ((3/2)ⁿ)^{ln 5/ln(3/2)}` is at most a
constant times `ln^{ln 5/ln(3/2)}(1/ϵ)` (8).
-/

namespace QCertBench.SK

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {d : ℕ}

theorem log_three_halves_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)

theorem skExponent_pos : 0 < skExponent :=
  div_pos (Real.log_pos (by norm_num)) log_three_halves_pos

/-- `((3/2)ⁿ)^{ln 5/ln(3/2)} = 5ⁿ`. -/
theorem three_halves_pow_rpow (n : ℕ) : ((3 / 2 : ℝ) ^ n) ^ skExponent = (5 : ℝ) ^ n := by
  have h1 : (0 : ℝ) < (3 / 2) ^ n := by positivity
  rw [Real.rpow_def_of_pos h1, Real.log_pow, skExponent]
  have : (n : ℝ) * Real.log (3 / 2) * (Real.log 5 / Real.log (3 / 2)) = n * Real.log 5 := by
    field_simp [log_three_halves_pos.ne']
  rw [this, ← Real.log_pow, Real.exp_log (by positivity)]

/-- The accuracy at the depth (7): `ϵ_n ≤ ϵ` for every `ϵ > 0`. -/
theorem epsSeq_depth_le {c ε₀ : ℝ} (hc : 1 ≤ c) (h0 : 0 < ε₀) (h1 : ε₀ * c ^ 2 < 1) {ε : ℝ}
    (hε : 0 < ε) : epsSeq c ε₀ (depth c ε₀ ε) ≤ ε := by
  have hc0 : 0 < c := by linarith
  by_cases hle : ε₀ ≤ ε
  · exact ((epsSeq_pos_le hc0 h0 h1 _).2).trans hle
  push Not at hle
  have ha0 : 0 < ε₀ * c ^ 2 := by positivity
  have hb0 : 0 < ε * c ^ 2 := by positivity
  have hba : ε * c ^ 2 < ε₀ * c ^ 2 := by gcongr
  set L := Real.log (1 / (ε₀ * c ^ 2)) with hL
  have hL0 : 0 < L := Real.log_pos (by rw [lt_one_div one_pos ha0]; simpa using h1)
  have hM : L < Real.log (1 / (ε * c ^ 2)) :=
    Real.log_lt_log (by positivity) (one_div_lt_one_div_of_lt hb0 hba)
  set r := Real.log (1 / (ε * c ^ 2)) / L with hr
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ hL0]; linarith
  set n := depth c ε₀ ε with hn
  have hx : Real.log r / Real.log (3 / 2) ≤ n := Nat.le_ceil _
  have hpow : r ≤ (3 / 2 : ℝ) ^ n := by
    have h2 : Real.log r ≤ Real.log ((3 / 2 : ℝ) ^ n) := by
      rw [Real.log_pow]; rwa [div_le_iff₀ log_three_halves_pos] at hx
    exact (Real.log_le_log_iff (by linarith) (by positivity)).1 h2
  rw [eq4 c ε₀ hc0 h0 n]
  have hmono : (ε₀ * c ^ 2) ^ ((3 / 2 : ℝ) ^ n) ≤ (ε₀ * c ^ 2) ^ r :=
    Real.rpow_le_rpow_of_exponent_ge ha0 h1.le (by exact_mod_cast hpow)
  have hval : (ε₀ * c ^ 2) ^ r = ε * c ^ 2 := by
    rw [Real.rpow_def_of_pos ha0, hr]
    have : Real.log (ε₀ * c ^ 2) = -L := by rw [hL, one_div, Real.log_inv, neg_neg]
    rw [this, show -L * (Real.log (1 / (ε * c ^ 2)) / L) = -Real.log (1 / (ε * c ^ 2)) by
      field_simp]
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hb0]
  calc 1 / c ^ 2 * (ε₀ * c ^ 2) ^ ((3 / 2 : ℝ) ^ n) ≤ 1 / c ^ 2 * (ε * c ^ 2) := by
        rw [← hval]; gcongr
    _ = ε := by field_simp

/-- The length at the depth (7): `5ⁿ ≤ B ln^{κ}(1/ϵ)` for `0 < ϵ ≤ 1/2`, with
`B = ((3/2)K₁)^κ + (ln 2)^{−κ}` and `K₁ = (1 + 2 ln c / ln 2)/L`. -/
theorem five_pow_depth_le {c ε₀ : ℝ} (hc : 1 ≤ c) (h0 : 0 < ε₀) (h1 : ε₀ * c ^ 2 < 1) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    (5 : ℝ) ^ depth c ε₀ ε ≤
      ((3 / 2 * ((1 + 2 * Real.log c / Real.log 2) / Real.log (1 / (ε₀ * c ^ 2)))) ^ skExponent +
        Real.log 2 ^ (-skExponent)) * Real.log (1 / ε) ^ skExponent := by
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < ε₀ * c ^ 2 := by positivity
  set L := Real.log (1 / (ε₀ * c ^ 2)) with hL
  have hL0 : 0 < L := Real.log_pos (by rw [lt_one_div one_pos ha0]; simpa using h1)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlε : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_one_div (by norm_num) hε]; linarith)
  have hlε0 : 0 < Real.log (1 / ε) := hl2.trans_le hlε
  have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc
  have κ0 := skExponent_pos
  set K₁ := (1 + 2 * Real.log c / Real.log 2) / L with hK
  have hK0 : 0 ≤ K₁ := by positivity
  have hlow : 1 ≤ Real.log 2 ^ (-skExponent) * Real.log (1 / ε) ^ skExponent := by
    rw [Real.rpow_neg hl2.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
    exact Real.rpow_le_rpow hl2.le hlε κ0.le
  have hA : 0 ≤ (3 / 2 * K₁) ^ skExponent * Real.log (1 / ε) ^ skExponent := by positivity
  set n := depth c ε₀ ε with hn
  set x := Real.log (Real.log (1 / (ε * c ^ 2)) / L) / Real.log (3 / 2) with hxdef
  have hnx : n = ⌈x⌉₊ := rfl
  rw [add_mul]
  by_cases hx : x ≤ 0
  · have : n = 0 := by rw [hnx]; exact Nat.ceil_eq_zero.2 hx
    rw [this, pow_zero]
    linarith
  push Not at hx
  set r := Real.log (1 / (ε * c ^ 2)) / L with hr
  have hlogr : Real.log r ≠ 0 := by
    intro h; rw [hxdef, h, zero_div] at hx; exact lt_irrefl _ hx
  have hr0 : r ≠ 0 := by intro h; rw [h, Real.log_zero] at hlogr; exact hlogr rfl
  have hn_lt : (n : ℝ) < x + 1 := by rw [hnx]; exact Nat.ceil_lt_add_one hx.le
  have hpow : (3 / 2 : ℝ) ^ n ≤ 3 / 2 * |r| := by
    have h1 : (3 / 2 : ℝ) ^ n = (3 / 2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
    have h2 : (3 / 2 : ℝ) ^ (n : ℝ) ≤ (3 / 2 : ℝ) ^ (x + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hn_lt.le
    have h3 : (3 / 2 : ℝ) ^ (x + 1) = 3 / 2 * |r| := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_def_of_pos (by norm_num), hxdef,
        mul_div_cancel₀ _ log_three_halves_pos.ne', Real.exp_log_eq_abs hr0]
      ring
    rw [h1]; exact h2.trans h3.le
  have hrabs : |r| ≤ K₁ * Real.log (1 / ε) := by
    have hsplit : Real.log (1 / (ε * c ^ 2)) = Real.log (1 / ε) - 2 * Real.log c := by
      rw [one_div, Real.log_inv, Real.log_mul hε.ne' (by positivity), Real.log_pow, one_div,
        Real.log_inv]
      push_cast; ring
    rw [hr, abs_div, abs_of_pos hL0, hsplit, div_le_iff₀ hL0, hK]
    have h2c : 2 * Real.log c ≤ 2 * Real.log c / Real.log 2 * Real.log (1 / ε) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hlε (by positivity)
    have habs : |Real.log (1 / ε) - 2 * Real.log c| ≤ Real.log (1 / ε) + 2 * Real.log c := by
      rw [abs_le]; constructor <;> linarith
    field_simp
    nlinarith
  have hfin : (5 : ℝ) ^ n ≤ (3 / 2 * K₁) ^ skExponent * Real.log (1 / ε) ^ skExponent := by
    rw [← three_halves_pow_rpow, ← Real.mul_rpow (by positivity) hlε0.le]
    apply Real.rpow_le_rpow (by positivity) _ κ0.le
    calc (3 / 2 : ℝ) ^ n ≤ 3 / 2 * |r| := hpow
      _ ≤ 3 / 2 * (K₁ * Real.log (1 / ε)) := by gcongr
      _ = 3 / 2 * K₁ * Real.log (1 / ε) := by ring
  have hB : 0 ≤ Real.log 2 ^ (-skExponent) * Real.log (1 / ε) ^ skExponent := by positivity
  linarith

/-- **DN05 (7)–(8), the algorithm's guarantee.** -/
theorem theorem1Algorithm : Theorem1Algorithm := by
  intro d 𝒢 h𝒢 c' c'' gc hgc ε₀ l₀ h0 h1 hnet
  obtain ⟨hc', hc''⟩ := hgc.pos
  have hc13 := cApprox_ge hc' hc''
  have hc1 : 1 ≤ cApprox c' c'' := by linarith
  have hrec := recursion d 𝒢 h𝒢 c' c'' gc hgc ε₀ l₀ h0 h1 hnet
  refine ⟨l₀ * ((3 / 2 * ((1 + 2 * Real.log (cApprox c' c'') / Real.log 2) /
      Real.log (1 / (ε₀ * cApprox c' c'' ^ 2)))) ^ skExponent +
        Real.log 2 ^ (-skExponent)), ?_⟩
  intro ε hε U hU
  obtain ⟨hs, hl, hd⟩ := hrec (depth (cApprox c' c'') ε₀ ε) U hU
  refine ⟨hs, hd.trans_le (epsSeq_depth_le hc1 h0 h1 hε), fun hε2 => ?_⟩
  have h5 := five_pow_depth_le hc1 h0 h1 hε hε2
  have hl' : ((solovayKitaev (lookup 𝒢 l₀) gc (depth (cApprox c' c'') ε₀ ε) U).length : ℝ) ≤
      (5 : ℝ) ^ depth (cApprox c' c'') ε₀ ε * l₀ := by exact_mod_cast hl
  calc _ ≤ (5 : ℝ) ^ depth (cApprox c' c'') ε₀ ε * l₀ := hl'
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg _)
    _ = _ := by ring

end

end QCertBench.SK
