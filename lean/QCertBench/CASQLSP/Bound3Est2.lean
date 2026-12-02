import QCertBench.CASQLSP.Bound3Est

/-!
# CASQLSP: `bound3 ≤ Kb · κ / T` (`bound3_le`)
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.DISCADIAB Finset

noncomputable section

lemma sum_le_T {T : ℕ} (hT : 0 < T) {s : Finset ℕ} (hs : s.card ≤ T) {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n ∈ s, f n ≤ B / (T : ℝ) ^ 2) : ∑ n ∈ s, f n ≤ B / T := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  calc ∑ n ∈ s, f n ≤ s.card • (B / (T : ℝ) ^ 2) := sum_le_card_nsmul s f _ h
    _ = (s.card : ℝ) * (B / (T : ℝ) ^ 2) := by rw [nsmul_eq_mul]
    _ ≤ (T : ℝ) * (B / (T : ℝ) ^ 2) := by
        gcongr
    _ = B / T := by field_simp

variable {a : ℝ} (ha : 0 ≤ a) {T : ℕ} (hT : 0 < T) (hTa : 4 * a ≤ T)
include ha hT hTa

/-- **`bound3 ≤ Kb · (a + 1)²/T`.** -/
theorem bound3_le : bound3 T (c1s a T) (c2s a T) (gaps a T) T ≤ Kb * (a + 1) ^ 2 / T := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hρ := rho_pos ha
  have hρ1 := rho_le ha
  have hρ2 : rho a ≤ (a + 1) ^ 2 := by nlinarith
  have hρsq : rho a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ hρ.le hρ1 2
  have hρa : rho a * a ≤ (a + 1) ^ 2 := by nlinarith
  -- the single terms
  have t1 : 12 * hatc T 1 (c1s a T) 0 / (T * checkΔ T (gaps a T) 0 ^ 2) ≤ 6144 * rho a / T := by
    have r := ratio1 ha hT hTa (Nat.zero_le T)
    have hu0 : uu a (tj T (0 - 1)) = 1 := by simp [uu, tj]
    rw [hu0, mul_one] at r
    have hd := checkΔ_pos' ha hT hTa (Nat.zero_le T)
    rw [div_le_div_iff₀ (by positivity) hTr]
    rw [div_le_iff₀ (pow_pos hd 2)] at r
    nlinarith
  have huT : uu a (tj T (T - 1)) ≤ a + 1 := by
    have := uu_mono ha (tj_le_one hT (Nat.sub_le T 1)); simp only [uu, mul_one] at this ⊢; linarith
  have t2 : 12 * hatc T 1 (c1s a T) T / (T * checkΔ T (gaps a T) T ^ 2) ≤ 6144 * (a + 1) ^ 2 / T := by
    have r := ratio1 ha hT hTa (le_refl T)
    have hd := checkΔ_pos' ha hT hTa (le_refl T)
    rw [div_le_div_iff₀ (by positivity) hTr]
    rw [div_le_iff₀ (pow_pos hd 2)] at r
    have h5 : 512 * rho a * uu a (tj T (T - 1)) ≤ 512 * (a + 1) ^ 2 := by nlinarith
    have h3 := r.trans (mul_le_mul_of_nonneg_right h5 (pow_pos hd 2).le)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 12 * T)
    linarith
  have t3 : 6 * hatc T 1 (c1s a T) T / (T * checkΔ T (gaps a T) T) ≤ 384 * rho a / T := by
    have r := ratio1' ha hT hTa (le_refl T)
    have hd := checkΔ_pos' ha hT hTa (le_refl T)
    rw [div_le_div_iff₀ (by positivity) hTr]
    rw [div_le_iff₀ hd] at r
    nlinarith
  -- the sums
  have s1 : ∑ n ∈ Ico 1 T, hatc T 1 (c1s a T) n ^ 2 / ((T : ℝ) ^ 2 * checkΔ T (gaps a T) n ^ 3) ≤
      32768 * rho a ^ 2 / T := by
    refine sum_le_T hT (by simp) (by positivity) fun n hn => ?_
    have hnT : n ≤ T := (Finset.mem_Ico.1 hn).2.le
    have r := ratio2 ha hT hTa hnT
    rw [mul_comm, ← div_div]
    exact div_le_div_of_nonneg_right r (by positivity)
  have s2 : ∑ n ∈ range T, hatc T 1 (c1s a T) n ^ 2 / ((T : ℝ) ^ 2 * checkΔ T (gaps a T) n ^ 2) ≤
      4096 * rho a ^ 2 / T := by
    refine sum_le_T hT (by simp) (by positivity) fun n hn => ?_
    have hnT : n ≤ T := (Finset.mem_range.1 hn).le
    have r := ratio3 ha hT hTa hnT
    rw [mul_comm, ← div_div]
    exact div_le_div_of_nonneg_right r (by positivity)
  have s3 : ∑ n ∈ Ico 1 T, hatc T 2 (c2s a T) n / ((T : ℝ) ^ 2 * checkΔ T (gaps a T) n ^ 2) ≤
      64 * (24 * rho a * a + 160 * rho a ^ 2) / T := by
    refine sum_le_T hT (by simp) (by positivity) fun n hn => ?_
    have hnT : n ≤ T := (Finset.mem_Ico.1 hn).2.le
    have r := ratio4 ha hT hTa hnT
    rw [mul_comm, ← div_div]
    exact div_le_div_of_nonneg_right r (by positivity)
  unfold bound3
  have hK : (6144 * rho a + 6144 * (a + 1) ^ 2 + 384 * rho a + 305 * (32768 * rho a ^ 2) +
      44 * (4096 * rho a ^ 2) + 32 * (64 * (24 * rho a * a + 160 * rho a ^ 2))) ≤ Kb * (a + 1) ^ 2 := by
    unfold Kb; nlinarith
  have hsum : 6144 * rho a / T + 6144 * (a + 1) ^ 2 / T + 384 * rho a / T +
      305 * (32768 * rho a ^ 2 / T) + 44 * (4096 * rho a ^ 2 / T) +
      32 * (64 * (24 * rho a * a + 160 * rho a ^ 2) / T) =
      (6144 * rho a + 6144 * (a + 1) ^ 2 + 384 * rho a + 305 * (32768 * rho a ^ 2) +
      44 * (4096 * rho a ^ 2) + 32 * (64 * (24 * rho a * a + 160 * rho a ^ 2))) / T := by ring
  calc _ ≤ 6144 * rho a / T + 6144 * (a + 1) ^ 2 / T + 384 * rho a / T +
        305 * (32768 * rho a ^ 2 / T) + 44 * (4096 * rho a ^ 2 / T) +
        32 * (64 * (24 * rho a * a + 160 * rho a ^ 2) / T) := by gcongr
    _ = _ := hsum
    _ ≤ Kb * (a + 1) ^ 2 / T := by gcongr

end

end QCertBench.CASQLSP
