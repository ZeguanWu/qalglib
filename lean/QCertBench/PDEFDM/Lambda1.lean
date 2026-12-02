import QCertBench.PDEFDM.Spectrum

/-!
# PDEFDM: the eigenvalue `λ_1` (CLO20 (3.14)–(3.16), (3.24), (3.26)–(3.27))

* `|cos x − 1 + x²/2| ≤ x⁴/24` for every real `x` (`abs_cos_sub_le`), the remainder estimate (3.14) uses;
  proved by monotonicity (`sin y ≥ y − y³/6` for `y ≥ 0`, then the quartic bound);
* `λ_1 + (π²/n²)∑ r_j j² = ∑ 2r_j(cos(πj/n) − 1 + (πj/n)²/2)` since `r_0 = −2∑r_j`, so (3.16) follows from
  `|r_j| ≤ 2/j²` and `∑_{j=1}^k j² ≤ k³`; with `∑ r_j j² = 1` this is (3.24);
* under `k < (6/π²)^{1/3} n^{2/3}`, `π²k³ < 6n²`, which gives (3.26)–(3.27).
-/

namespace QCertBench.PDEFDM

open Finset

theorem sin_ge_cubic {y : ℝ} (hy : 0 ≤ y) : y - y ^ 3 / 6 ≤ Real.sin y := by
  have hg : ∀ z : ℝ, HasDerivAt (fun z => Real.sin z - z + z ^ 3 / 6)
      (Real.cos z - 1 + z ^ 2 / 2) z := by
    intro z
    have h := ((Real.hasDerivAt_sin z).sub (hasDerivAt_id' z)).add ((hasDerivAt_pow 3 z).div_const 6)
    have hv : Real.cos z - 1 + ((3 : ℕ) : ℝ) * z ^ (3 - 1) / 6 = Real.cos z - 1 + z ^ 2 / 2 := by
      rw [show (3 - 1 : ℕ) = 2 from rfl]; push_cast; ring
    rw [hv] at h
    exact h
  have hmono : Monotone fun z : ℝ => Real.sin z - z + z ^ 3 / 6 :=
    monotone_of_deriv_nonneg (fun z => (hg z).differentiableAt) fun z => by
      rw [(hg z).deriv]
      linarith [Real.one_sub_sq_div_two_le_cos (x := z)]
  have h := hmono hy
  simp only [Real.sin_zero] at h
  linarith

theorem cos_le_quartic (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  wlog hx : 0 ≤ x generalizing x
  · have h := this (-x) (by linarith)
    rw [Real.cos_neg] at h
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    rw [h2, h4] at h
    exact h
  have hf : ∀ z : ℝ, HasDerivAt (fun z => 1 - z ^ 2 / 2 + z ^ 4 / 24 - Real.cos z)
      (-z + z ^ 3 / 6 + Real.sin z) z := by
    intro z
    have h := (((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_pow 2 z).div_const 2)).add
      ((hasDerivAt_pow 4 z).div_const 24)).sub (Real.hasDerivAt_cos z)
    convert h using 1
    simp only [Nat.cast_ofNat]
    ring
  have hmono : MonotoneOn (fun z : ℝ => 1 - z ^ 2 / 2 + z ^ 4 / 24 - Real.cos z) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun z _ => (hf z).continuousAt.continuousWithinAt
    · exact fun z _ => (hf z).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici, Set.mem_Ioi] at hz
      rw [(hf z).deriv]
      linarith [sin_ge_cubic hz.le]
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [Real.cos_zero] at h
  linarith

/-- The remainder of (3.14): `|cos x − 1 + x²/2| ≤ x⁴/24`. -/
theorem abs_cos_sub_le (x : ℝ) : |Real.cos x - 1 + x ^ 2 / 2| ≤ x ^ 4 / 24 := by
  rw [abs_le]
  constructor
  · have := Real.one_sub_sq_div_two_le_cos (x := x)
    nlinarith [sq_nonneg (x ^ 2)]
  · linarith [cos_le_quartic x]

/-- `λ_1 + (π²/n²)∑ r_j j² = ∑ 2r_j (cos(πj/n) − 1 + (πj/n)²/2)`. -/
theorem lambda1_expand (n k : ℕ) :
    eigval n k 1 + Real.pi ^ 2 / (n : ℝ) ^ 2 * ∑ j ∈ Icc 1 k, coeff k j * (j : ℝ) ^ 2 =
      ∑ j ∈ Icc 1 k, 2 * coeff k j *
        (Real.cos (Real.pi * j / n) - 1 + (Real.pi * j / n) ^ 2 / 2) := by
  rw [eigval, coeff0, mul_sum, mul_sum, Nat.cast_one, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_one]
  ring

/-- `∑_{j=1}^k j² ≤ k³`. -/
theorem sum_sq_le (k : ℕ) : ∑ j ∈ Icc 1 k, (j : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by
  calc ∑ j ∈ Icc 1 k, (j : ℝ) ^ 2 ≤ ∑ _j ∈ Icc 1 k, (k : ℝ) ^ 2 := by
        refine sum_le_sum fun j hj => ?_
        rw [mem_Icc] at hj
        have : (j : ℝ) ≤ k := by exact_mod_cast hj.2
        exact pow_le_pow_left₀ (by positivity) this 2
    _ = (k : ℝ) ^ 3 := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show k + 1 - 1 = k by omega]
        ring

/-- **CLO20 (3.16)**. -/
theorem lambda1_err (n k : ℕ) (hn : 1 ≤ n) :
    |∑ j ∈ Icc 1 k, 2 * coeff k j * (Real.cos (Real.pi * j / n) - 1 + (Real.pi * j / n) ^ 2 / 2)| ≤
      Real.pi ^ 4 * (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 4) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc _ ≤ ∑ j ∈ Icc 1 k,
        |2 * coeff k j * (Real.cos (Real.pi * j / n) - 1 + (Real.pi * j / n) ^ 2 / 2)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Icc 1 k, 2 * (2 / (j : ℝ) ^ 2) * ((Real.pi * j / n) ^ 4 / 24) := by
        refine sum_le_sum fun j hj => ?_
        rw [mem_Icc] at hj
        rw [abs_mul, abs_mul, abs_two]
        have h1 := abs_coeff_le hj.1 hj.2
        have h2 := abs_cos_sub_le (Real.pi * j / n)
        have h3 : 0 ≤ (Real.pi * j / n) ^ 4 / 24 := by positivity
        gcongr
    _ = ∑ j ∈ Icc 1 k, Real.pi ^ 4 / (6 * (n : ℝ) ^ 4) * (j : ℝ) ^ 2 := by
        refine sum_congr rfl fun j hj => ?_
        rw [mem_Icc] at hj
        have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp
        ring
    _ = Real.pi ^ 4 / (6 * (n : ℝ) ^ 4) * ∑ j ∈ Icc 1 k, (j : ℝ) ^ 2 := by rw [mul_sum]
    _ ≤ Real.pi ^ 4 / (6 * (n : ℝ) ^ 4) * (k : ℝ) ^ 3 := by
        gcongr
        exact sum_sq_le k
    _ = Real.pi ^ 4 * (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 4) := by ring

/-- `k < (6/π²)^{1/3} n^{2/3}` gives `π²k³ < 6n²`. -/
theorem cube_of_kcond {n k : ℕ}
    (h : (k : ℝ) < (6 / Real.pi ^ 2) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) :
    Real.pi ^ 2 * (k : ℝ) ^ 3 < 6 * (n : ℝ) ^ 2 := by
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have h3 := pow_lt_pow_left₀ h (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
  have hc : ((6 / Real.pi ^ 2) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 =
      6 / Real.pi ^ 2 * (n : ℝ) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast
      ((n : ℝ) ^ ((2 : ℝ) / 3)), ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hc] at h3
  have h4 := mul_lt_mul_of_pos_left h3 hpi
  rw [show Real.pi ^ 2 * (6 / Real.pi ^ 2 * (n : ℝ) ^ 2) = 6 * (n : ℝ) ^ 2 by field_simp] at h4
  exact h4

/-- **CLO20 (3.16), (3.24), (3.26)–(3.27).** -/
theorem lambda1 : Lambda1 := by
  intro n k hn hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h16 : |eigval n k 1 + Real.pi ^ 2 / (n : ℝ) ^ 2 * ∑ j ∈ Icc 1 k, coeff k j * (j : ℝ) ^ 2| ≤
      Real.pi ^ 4 * (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 4) := by
    rw [lambda1_expand]; exact lambda1_err n k hn
  have hsum : ∑ j ∈ Icc 1 k, coeff k j * (j : ℝ) ^ 2 = 1 := by
    have := eq323 k hk; linarith
  have h24 : eigval n k 1 ≤ -(Real.pi ^ 2 / (n : ℝ) ^ 2) + Real.pi ^ 4 * (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 4) := by
    rw [hsum, mul_one] at h16
    linarith [(abs_le.1 h16).2]
  refine ⟨h16, h24, fun hkc => ⟨?_, ?_⟩⟩
  · have heq : -(Real.pi ^ 2 / (n : ℝ) ^ 2) + Real.pi ^ 4 * (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 4) =
        -(Real.pi ^ 2 / (n : ℝ) ^ 2) * (1 - Real.pi ^ 2 * (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2)) := by
      field_simp
      ring
    rw [← heq]; exact h24
  · have hc := cube_of_kcond hkc
    have hpos : 0 < 1 - Real.pi ^ 2 * (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2) := by
      rw [sub_pos, div_lt_one (by positivity)]; exact hc
    have hneg : -(Real.pi ^ 2 / (n : ℝ) ^ 2) < 0 := by
      have : 0 < Real.pi ^ 2 / (n : ℝ) ^ 2 := by positivity
      linarith
    exact mul_neg_of_neg_of_pos hneg hpos

end QCertBench.PDEFDM
