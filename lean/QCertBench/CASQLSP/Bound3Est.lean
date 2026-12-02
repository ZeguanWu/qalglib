import QCertBench.CASQLSP.Hyp3Sched4

/-!
# CASQLSP: `bound3 ≤ K κ / T` along the schedule (CAS22 Theorem 17 without its constants)

With `u = u(t_{n−1})`: `ĉ₁(n) ≤ 8ρ/u³`, `ĉ₂(n) ≤ (24ρa + 160ρ²)/u⁴`, `Δ̌(n) ≥ 1/(8u²)`. At `p = 3/2` the
powers of `u` cancel in every sum of CAS22 (15) (`ĉ₁²/Δ̌³ ≤ 32768ρ²`, `ĉ₁²/Δ̌² ≤ 4096ρ²`,
`ĉ₂/Δ̌² ≤ 64(24ρa + 160ρ²)`), so each sum is `O(κ/T)`; the three single terms are `O(κ/T)` because
`u ≤ √κ`. `bound3_le`: `bound3 ≤ Kb · (a + 1)²/T` with `Kb = 2²⁴`, for `T ≥ max(4a, 256(a+1))`.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.DISCADIAB

noncomputable section

/-- The constant of `bound3_le`. -/
def Kb : ℝ := 2 ^ 24

section

variable {a : ℝ} (ha : 0 ≤ a) {T : ℕ} (hT : 0 < T) (hTa : 4 * a ≤ T)
include ha hT hTa

lemma checkΔ_ge {n : ℕ} (hn : n ≤ T) :
    1 / (8 * uu a (tj T (n - 1)) ^ 2) ≤ checkΔ T (gaps a T) n :=
  (gaps_succ_ge ha hT hTa hn).trans (checkΔ_gaps_ge ha hn)

lemma checkΔ_pos' {n : ℕ} (hn : n ≤ T) : 0 < checkΔ T (gaps a T) n := by
  have h1 := checkΔ_ge ha hT hTa hn
  have h2 := uu_pos ha (tj_nonneg T (n - 1))
  exact lt_of_lt_of_le (div_pos one_pos (mul_pos (by norm_num) (pow_pos h2 2))) h1

lemma hatc1_nonneg (n : ℕ) : 0 ≤ hatc T 1 (c1s a T) n := by
  unfold hatc
  apply Real.sSup_nonneg
  rintro x ⟨j, -, rfl⟩
  unfold c1s; have := uu_pos ha (tj_nonneg T j); have := rho_pos ha; positivity

lemma hatc2_nonneg (n : ℕ) : 0 ≤ hatc T 2 (c2s a T) n := by
  unfold hatc
  apply Real.sSup_nonneg
  rintro x ⟨j, -, rfl⟩
  unfold c2s; have := uu_pos ha (tj_nonneg T j); have := rho_pos ha; positivity

/-- `ĉ₁/Δ̌² ≤ 512ρu`. -/
lemma ratio1 {n : ℕ} (hn : n ≤ T) :
    hatc T 1 (c1s a T) n / checkΔ T (gaps a T) n ^ 2 ≤ 512 * rho a * uu a (tj T (n - 1)) := by
  set u := uu a (tj T (n - 1))
  have hu := uu_pos ha (tj_nonneg T (n - 1))
  have hc := hatc_c1s_le ha (T := T) n
  have hd := checkΔ_ge ha hT hTa hn
  have hd0 := checkΔ_pos' ha hT hTa hn
  have hρ := rho_pos ha
  have hu0 : u ≠ 0 := hu.ne'
  rw [div_le_iff₀ (pow_pos hd0 2)]
  have hd2 : (1 / (8 * u ^ 2)) ^ 2 ≤ checkΔ T (gaps a T) n ^ 2 := pow_le_pow_left₀ (by have := pow_pos hu 2; positivity) hd 2
  calc hatc T 1 (c1s a T) n ≤ 8 * rho a / u ^ 3 := hc
    _ = 512 * rho a * u * (1 / (8 * u ^ 2)) ^ 2 := by field_simp; ring
    _ ≤ 512 * rho a * u * checkΔ T (gaps a T) n ^ 2 := by gcongr

/-- `ĉ₁/Δ̌ ≤ 64ρ`. -/
lemma ratio1' {n : ℕ} (hn : n ≤ T) :
    hatc T 1 (c1s a T) n / checkΔ T (gaps a T) n ≤ 64 * rho a := by
  set u := uu a (tj T (n - 1))
  have hu := uu_pos ha (tj_nonneg T (n - 1))
  have hu1 := one_le_uu ha (tj_nonneg T (n - 1))
  have hc := hatc_c1s_le ha (T := T) n
  have hd := checkΔ_ge ha hT hTa hn
  have hd0 := checkΔ_pos' ha hT hTa hn
  have hρ := rho_pos ha
  have hu0 : u ≠ 0 := hu.ne'
  rw [div_le_iff₀ hd0]
  calc hatc T 1 (c1s a T) n ≤ 8 * rho a / u ^ 3 := hc
    _ = 64 * rho a * (1 / (8 * u ^ 2)) / u := by field_simp; ring
    _ ≤ 64 * rho a * (1 / (8 * u ^ 2)) / 1 := by gcongr
    _ ≤ 64 * rho a * checkΔ T (gaps a T) n := by rw [div_one]; gcongr

/-- `ĉ₁²/Δ̌³ ≤ 32768ρ²`. -/
lemma ratio2 {n : ℕ} (hn : n ≤ T) :
    hatc T 1 (c1s a T) n ^ 2 / checkΔ T (gaps a T) n ^ 3 ≤ 32768 * rho a ^ 2 := by
  set u := uu a (tj T (n - 1))
  have hu := uu_pos ha (tj_nonneg T (n - 1))
  have hc := hatc_c1s_le ha (T := T) n
  have hc0 := hatc1_nonneg ha hT hTa (T := T) n
  have hd := checkΔ_ge ha hT hTa hn
  have hd0 := checkΔ_pos' ha hT hTa hn
  have hρ := rho_pos ha
  have hu0 : u ≠ 0 := hu.ne'
  rw [div_le_iff₀ (pow_pos hd0 3)]
  have hd3 : (1 / (8 * u ^ 2)) ^ 3 ≤ checkΔ T (gaps a T) n ^ 3 := pow_le_pow_left₀ (by have := pow_pos hu 2; positivity) hd 3
  calc hatc T 1 (c1s a T) n ^ 2 ≤ (8 * rho a / u ^ 3) ^ 2 := pow_le_pow_left₀ hc0 hc 2
    _ = 32768 * rho a ^ 2 * (1 / (8 * u ^ 2)) ^ 3 := by field_simp; ring
    _ ≤ 32768 * rho a ^ 2 * checkΔ T (gaps a T) n ^ 3 := by gcongr

/-- `ĉ₁²/Δ̌² ≤ 4096ρ²`. -/
lemma ratio3 {n : ℕ} (hn : n ≤ T) :
    hatc T 1 (c1s a T) n ^ 2 / checkΔ T (gaps a T) n ^ 2 ≤ 4096 * rho a ^ 2 := by
  set u := uu a (tj T (n - 1))
  have hu := uu_pos ha (tj_nonneg T (n - 1))
  have hu1 := one_le_uu ha (tj_nonneg T (n - 1))
  have hc := hatc_c1s_le ha (T := T) n
  have hc0 := hatc1_nonneg ha hT hTa (T := T) n
  have hd := checkΔ_ge ha hT hTa hn
  have hd0 := checkΔ_pos' ha hT hTa hn
  have hρ := rho_pos ha
  have hu0 : u ≠ 0 := hu.ne'
  rw [div_le_iff₀ (pow_pos hd0 2)]
  have hd2 : (1 / (8 * u ^ 2)) ^ 2 ≤ checkΔ T (gaps a T) n ^ 2 := pow_le_pow_left₀ (by have := pow_pos hu 2; positivity) hd 2
  have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
  calc hatc T 1 (c1s a T) n ^ 2 ≤ (8 * rho a / u ^ 3) ^ 2 := pow_le_pow_left₀ hc0 hc 2
    _ = 4096 * rho a ^ 2 * (1 / (8 * u ^ 2)) ^ 2 / u ^ 2 := by field_simp; ring
    _ ≤ 4096 * rho a ^ 2 * (1 / (8 * u ^ 2)) ^ 2 / 1 := by gcongr
    _ ≤ 4096 * rho a ^ 2 * checkΔ T (gaps a T) n ^ 2 := by rw [div_one]; gcongr

/-- `ĉ₂/Δ̌² ≤ 64(24ρa + 160ρ²)`. -/
lemma ratio4 {n : ℕ} (hn : n ≤ T) :
    hatc T 2 (c2s a T) n / checkΔ T (gaps a T) n ^ 2 ≤ 64 * (24 * rho a * a + 160 * rho a ^ 2) := by
  set u := uu a (tj T (n - 1))
  have hu := uu_pos ha (tj_nonneg T (n - 1))
  have hc := hatc_c2s_le ha (T := T) n
  have hd := checkΔ_ge ha hT hTa hn
  have hd0 := checkΔ_pos' ha hT hTa hn
  have hρ := rho_pos ha
  have hK : 0 ≤ 24 * rho a * a + 160 * rho a ^ 2 := by positivity
  have hu0 : u ≠ 0 := hu.ne'
  rw [div_le_iff₀ (pow_pos hd0 2)]
  have hd2 : (1 / (8 * u ^ 2)) ^ 2 ≤ checkΔ T (gaps a T) n ^ 2 := pow_le_pow_left₀ (by have := pow_pos hu 2; positivity) hd 2
  calc hatc T 2 (c2s a T) n ≤ (24 * rho a * a + 160 * rho a ^ 2) / u ^ 4 := hc
    _ = 64 * (24 * rho a * a + 160 * rho a ^ 2) * (1 / (8 * u ^ 2)) ^ 2 := by field_simp; ring
    _ ≤ 64 * (24 * rho a * a + 160 * rho a ^ 2) * checkΔ T (gaps a T) n ^ 2 := by gcongr

end

end

end QCertBench.CASQLSP
