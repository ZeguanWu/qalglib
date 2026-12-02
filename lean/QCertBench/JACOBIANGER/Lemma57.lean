import QCertBench.JACOBIANGER.Tail
import QCertBench.JACOBIANGER.RFun

/-!
# JACOBIANGER: GSLW Lemma 57 and the block's truncation claim

* `lemma57 : Lemma57`: GSLW's proof. The truncation error is the tail of the Jacobi–Anger
  series from the index `R` (cos) or `R + 1` (sin), at most `2 ∑_ℓ |J_{q+2ℓ}(t)|` with
  `q = 2R + 2` or `2R + 3` because `|T_n(x)| ≤ 1`; then (56), and `tail_bound_le_eps`: since
  `q > r(e|t|/2, 5ε/4)`, `(e|t|/(2q))^q ≤ 5ε/4`, and `1.07/√q ≤ 1.07/√2 < 4/5` (issue JA-2).
* `blockTruncation : BlockTruncation` with `C = e/2`: `2R ≤ r(e|t|/2, 5ε/4) ≤ r(e|t|/2, ε)
  ≤ (e/2) r(|t|, ε)` (`r_anti`, `r_mul_le`).
-/

namespace QCertBench.JACOBIANGER
open scoped Nat
open Real Polynomial Polynomial.Chebyshev

theorem natDegree_cosPoly_le (t : ℝ) (R : ℕ) : (cosPoly t R).natDegree ≤ 2 * R := by
  unfold cosPoly
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine (natDegree_mul_le (p := (2 : ℝ[X]))).trans ?_
  rw [show (2 : ℝ[X]) = C 2 from rfl, natDegree_C, zero_add]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_T]
  simp only [Finset.mem_Icc] at hk
  omega

theorem natDegree_sinPoly_le (t : ℝ) (R : ℕ) : (sinPoly t R).natDegree ≤ 2 * R + 1 := by
  unfold sinPoly
  refine (natDegree_mul_le (p := (2 : ℝ[X]))).trans ?_
  rw [show (2 : ℝ[X]) = C 2 from rfl, natDegree_C, zero_add]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_T]
  simp only [Finset.mem_range] at hk
  omega

theorem sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (R : ℕ) :
    ∑ k ∈ Finset.Icc 1 R, f k = ∑ k ∈ Finset.range R, f (k + 1) := by
  induction R with
  | zero => simp
  | succ R ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem eval_cosPoly (t : ℝ) (R : ℕ) (x : ℝ) :
    (cosPoly t R).eval x = J 0 t + ∑ k ∈ Finset.range R,
      2 * (-1) ^ (k + 1) * J (2 * (k + 1)) t * (T ℝ (2 * (k + 1) : ℕ)).eval x := by
  unfold cosPoly
  rw [eval_add, eval_C, eval_mul, eval_finsetSum, Finset.mul_sum, sum_Icc_one_eq_sum_range]
  simp only [eval_mul, eval_C, eval_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem eval_sinPoly (t : ℝ) (R : ℕ) (x : ℝ) :
    (sinPoly t R).eval x = ∑ k ∈ Finset.range (R + 1),
      2 * (-1) ^ k * J (2 * k + 1) t * (T ℝ (2 * k + 1 : ℕ)).eval x := by
  unfold sinPoly
  rw [eval_mul, eval_finsetSum, Finset.mul_sum]
  simp only [eval_mul, eval_C, eval_ofNat]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The last step of GSLW's proof of Lemma 57 (with JA-2's fix): if `q ≥ 2` and
`q ≥ ρ = r(e|t|/2, 5ε/4)`, then `(1.07/√q) (e|t|/(2q))^q ≤ (4/5)(5ε/4) = ε`. -/
theorem tail_bound_le_eps {t ε : ℝ} (ht : t ≠ 0) (hε0 : 0 < ε) (hε1 : ε < 1 / exp 1) (q : ℕ)
    (hq : 2 ≤ q) (hρq : r (exp 1 * |t| / 2) (5 / 4 * ε) ≤ q) :
    1.07 / √q * (exp 1 * |t| / (2 * q)) ^ q ≤ ε := by
  have he := Real.exp_one_gt_d9
  have ht' : 0 < exp 1 * |t| / 2 := by have := abs_pos.mpr ht; positivity
  have hε' : 5 / 4 * ε < 1 := by
    have : 1 / exp 1 < 1 / 2 := by rw [one_div_lt_one_div (exp_pos 1) (by norm_num)]; linarith
    linarith
  obtain ⟨hρ1, hρ2⟩ := r_spec ht' (by positivity) hε'
  set ρ := r (exp 1 * |t| / 2) (5 / 4 * ε)
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpow : (exp 1 * |t| / (2 * q)) ^ q ≤ 5 / 4 * ε := by
    have := (strictAntiOn_rpow ht').antitoneOn (Set.mem_Ici.mpr hρ1.le)
      (Set.mem_Ici.mpr (hρ1.le.trans hρq)) hρq
    rw [hρ2, Real.rpow_natCast] at this
    rwa [show exp 1 * |t| / 2 / q = exp 1 * |t| / (2 * q) by ring] at this
  have hsq : √2 ≤ √q := Real.sqrt_le_sqrt hq'
  have hs2 : (1.3375 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hc : 1.07 / √q ≤ 4 / 5 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hX : 0 ≤ (exp 1 * |t| / (2 * q)) ^ q := by positivity
  calc 1.07 / √q * (exp 1 * |t| / (2 * q)) ^ q ≤ 4 / 5 * (5 / 4 * ε) := by gcongr
    _ = ε := by ring

/-- `2R + 2 > ρ` for `R = ⌊ρ/2⌋`. -/
theorem lt_two_floor_add_two (ρ : ℝ) : ρ < 2 * ⌊ρ / 2⌋₊ + 2 := by
  have := Nat.lt_floor_add_one (ρ / 2)
  linarith

theorem lemma57 : Lemma57 := by
  intro t ht ε hε0 hε1
  have he := Real.exp_one_gt_d9
  have hta : 0 < |t| := abs_pos.mpr ht
  have ht' : 0 < exp 1 * |t| / 2 := by positivity
  have hε' : 5 / 4 * ε < 1 := by
    have : 1 / exp 1 < 1 / 2 := by rw [one_div_lt_one_div (exp_pos 1) (by norm_num)]; linarith
    linarith
  obtain ⟨hρ1, -⟩ := r_spec ht' (by positivity) hε'
  set ρ := r (exp 1 * |t| / 2) (5 / 4 * ε) with hρdef
  set R := R57 t ε with hR
  have hRρ : ρ < 2 * R + 2 := by
    have := lt_two_floor_add_two ρ
    rw [hR, R57]; exact_mod_cast this
  have hta2 : |t| ≤ exp 1 * |t| / 2 := by nlinarith
  refine ⟨natDegree_cosPoly_le t R, natDegree_sinPoly_le t R, fun x hx => ?_⟩
  have hx1 : |x| ≤ 1 := abs_le.mpr hx
  obtain ⟨hcos, hsin⟩ := jacobiAnger t x hx
  constructor
  · -- the even series, from the index `R`
    set q := 2 * R + 2 with hq
    have hq1 : 1 ≤ q := by omega
    have hqt : |t| - 1 ≤ (q : ℝ) := by
      have : ((2 * R + 2 : ℕ) : ℝ) = 2 * R + 2 := by push_cast; ring
      rw [hq, this]; linarith
    obtain ⟨hs, h56a, h56b⟩ := eq56 q hq1 t hqt
    have htail := (hasSum_nat_add_iff' R).mpr hcos
    have hval : cos (t * x) - (cosPoly t R).eval x = cos (t * x) - J 0 t - ∑ i ∈ Finset.range R,
        2 * (-1) ^ (i + 1) * J (2 * (i + 1)) t * (T ℝ (2 * (i + 1) : ℕ)).eval x := by
      rw [eval_cosPoly]; ring
    have hb := htail.norm_le_of_bounded (hs.mul_left 2).hasSum fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        abs_two, mul_one, show 2 * (k + R + 1) = q + 2 * k by omega]
      exact mul_le_of_le_one_right (by positivity) (abs_eval_T_real_le_one _ hx1)
    rw [Real.norm_eq_abs, ← hval, tsum_mul_left] at hb
    refine hb.trans (h56a.trans (h56b.trans ?_))
    exact tail_bound_le_eps ht hε0 hε1 q (by omega) (by
      have : ((2 * R + 2 : ℕ) : ℝ) = 2 * R + 2 := by push_cast; ring
      rw [hq, this]; exact hRρ.le)
  · -- the odd series, from the index `R + 1`
    set q := 2 * R + 3 with hq
    have hq1 : 1 ≤ q := by omega
    have hqt : |t| - 1 ≤ (q : ℝ) := by
      have : ((2 * R + 3 : ℕ) : ℝ) = 2 * R + 3 := by push_cast; ring
      rw [hq, this]; linarith
    obtain ⟨hs, h56a, h56b⟩ := eq56 q hq1 t hqt
    have htail := (hasSum_nat_add_iff' (R + 1)).mpr hsin
    have hval : sin (t * x) - (sinPoly t R).eval x = sin (t * x) - ∑ i ∈ Finset.range (R + 1),
        2 * (-1) ^ i * J (2 * i + 1) t * (T ℝ (2 * i + 1 : ℕ)).eval x := by
      rw [eval_sinPoly]
    have hb := htail.norm_le_of_bounded (hs.mul_left 2).hasSum fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        abs_two, mul_one, show 2 * (k + (R + 1)) + 1 = q + 2 * k by omega]
      exact mul_le_of_le_one_right (by positivity) (abs_eval_T_real_le_one _ hx1)
    rw [Real.norm_eq_abs, ← hval, tsum_mul_left] at hb
    refine hb.trans (h56a.trans (h56b.trans ?_))
    exact tail_bound_le_eps ht hε0 hε1 q (by omega) (by
      have : ((2 * R + 3 : ℕ) : ℝ) = 2 * R + 3 := by push_cast; ring
      rw [hq, this]; linarith)

/-- `r(ct, ε) ≤ c r(t, ε)` for `c ≥ 1`. -/
theorem r_mul_le {t ε c : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε < 1) (hc : 1 ≤ c) :
    r (c * t) ε ≤ c * r t ε := by
  obtain ⟨h1, h2⟩ := r_spec ht hε0 hε1
  have hc0 : 0 < c := by linarith
  refine r_le (by positivity) hε0 hε1 (mul_le_mul_of_nonneg_left h1.le hc0.le) ?_
  rw [mul_div_mul_left _ _ hc0.ne', mul_comm c, Real.rpow_mul (by
    have := ht.trans h1; positivity), h2]
  calc ε ^ c ≤ ε ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hc
    _ = ε := Real.rpow_one ε

/-- `r(t, ε') ≤ r(t, ε)` for `ε ≤ ε' < 1`. -/
theorem r_anti {t ε ε' : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hεε' : ε ≤ ε') (hε' : ε' < 1) :
    r t ε' ≤ r t ε := by
  obtain ⟨h1, h2⟩ := r_spec ht hε0 (hεε'.trans_lt hε')
  exact r_le ht (hε0.trans_le hεε') hε' h1.le (h2.le.trans hεε')

theorem blockTruncation : BlockTruncation := by
  refine ⟨exp 1 / 2, by positivity, fun t ht ε hε0 hε1 => ⟨R57 t ε, ?_⟩⟩
  have he := Real.exp_one_gt_d9
  have hta : 0 < |t| := abs_pos.mpr ht
  have hε' : 5 / 4 * ε < 1 := by
    have : 1 / exp 1 < 1 / 2 := by rw [one_div_lt_one_div (exp_pos 1) (by norm_num)]; linarith
    linarith
  have hε1' : ε < 1 := by linarith
  have ht' : 0 < exp 1 * |t| / 2 := by positivity
  obtain ⟨hρ1, -⟩ := r_spec ht' (by positivity) hε'
  have hR : (2 * R57 t ε : ℝ) ≤ r (exp 1 * |t| / 2) (5 / 4 * ε) := by
    have := Nat.floor_le (by linarith : 0 ≤ r (exp 1 * |t| / 2) (5 / 4 * ε) / 2)
    rw [R57]; linarith
  have hchain : r (exp 1 * |t| / 2) (5 / 4 * ε) ≤ exp 1 / 2 * r |t| ε := by
    calc r (exp 1 * |t| / 2) (5 / 4 * ε) ≤ r (exp 1 * |t| / 2) ε :=
          r_anti ht' hε0 (by linarith) hε'
      _ = r (exp 1 / 2 * |t|) ε := by ring_nf
      _ ≤ exp 1 / 2 * r |t| ε := r_mul_le hta hε0 hε1' (by linarith)
  obtain ⟨-, -, herr⟩ := lemma57 t ht ε hε0 hε1
  refine ⟨?_, ?_, herr⟩
  · have := natDegree_cosPoly_le t (R57 t ε)
    have h : ((cosPoly t (R57 t ε)).natDegree : ℝ) ≤ 2 * R57 t ε := by exact_mod_cast this
    linarith
  · have := natDegree_sinPoly_le t (R57 t ε)
    have h : ((sinPoly t (R57 t ε)).natDegree : ℝ) ≤ 2 * R57 t ε + 1 := by exact_mod_cast this
    linarith

end QCertBench.JACOBIANGER

