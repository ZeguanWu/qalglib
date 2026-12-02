import QCertBench.APPROXINV.Coeff
import QCertBench.APPROXERF.Gauss

/-!
# APPROXINV: `CKS` Lemmas 17–19 and `GSLW` Lemma 40

* `lemma17`: `CKS` (75)–(76).
* `lemma18`: (77) on `[−1, 1]`, from `x · (77) = 1 − (1 − x²)^b` (`x_mul_eval_chebSum`); at `x = 0` both
  sides are `0` (R5).
* `lemma19`: (90)–(91) with (89) (`coeffCKS_le_exp`) and `|T_n| ≤ 1` on `[−1, 1]`; `tail_le` is the argument
  for any truncation index above `j₀`, so it also covers `GSLW`'s `J = ⌈j₀⌉`. The order bound
  `O(√(b max(1, log(b/ε))))` has the constant `5`.
* `lemma40`: the local derivation of R8, with the constant `28`.

The parity of the odd Chebyshev polynomials is `APPROXERF.coeff_T_int` (accepted).
-/

namespace QCertBench.APPROXINV

open Polynomial QCertBench.QSPCHAR

noncomputable section

/-! ### `CKS` Lemma 17 -/

theorem lemma17 : Lemma17 := by
  intro κ d ε hκ hd hε b hb x hx
  set K := κ * d with hK
  have hKpos : 0 < K := mul_pos hκ hd
  have hK' : 0 < 1 / K := one_div_pos.mpr hKpos
  have hx1 : |x| ≤ 1 ∧ 1 / K ≤ |x| := by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_neg (by linarith)]
      constructor <;> linarith
    · rw [abs_of_pos (by linarith)]
      exact ⟨h2, h1⟩
  have hxpos : 0 < |x| := lt_of_lt_of_le hK' hx1.2
  have hx0 : x ≠ 0 := abs_pos.mp hxpos
  have hxsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hK1 : 1 / K ^ 2 ≤ x ^ 2 := by
    rw [hxsq, one_div, ← inv_pow, ← one_div]
    gcongr
    exact hx1.2
  have hx2 : x ^ 2 ≤ 1 := by
    rw [hxsq]
    nlinarith [hx1.1, abs_nonneg x]
  have hdiff : fCKS b x - 1 / x = -((1 - x ^ 2) ^ b / x) := by
    unfold fCKS
    field_simp
    ring
  rw [hdiff, abs_neg, abs_div, abs_of_nonneg (pow_nonneg (by linarith) b)]
  have hA : (1 - x ^ 2) ^ b ≤ Real.exp (-(b : ℝ) / K ^ 2) := by
    calc (1 - x ^ 2) ^ b ≤ (1 - 1 / K ^ 2) ^ b := pow_le_pow_left₀ (by linarith) (by linarith) b
      _ ≤ Real.exp (-(1 / K ^ 2)) ^ b :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) b
      _ = Real.exp (-(b : ℝ) / K ^ 2) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hB : Real.exp (-(b : ℝ) / K ^ 2) ≤ ε / K := by
    have hlog : Real.log (K / ε) ≤ b / K ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc Real.exp (-(b : ℝ) / K ^ 2) ≤ Real.exp (-Real.log (K / ε)) := by
          rw [Real.exp_le_exp, neg_div]
          linarith
      _ = ε / K := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  calc (1 - x ^ 2) ^ b / |x| ≤ (ε / K) / |x| := by gcongr; linarith
    _ ≤ (ε / K) / (1 / K) := by gcongr; exact hx1.2
    _ = ε := by field_simp

/-! ### `CKS` Lemma 18 -/

theorem lemma18 : Lemma18 := by
  intro b x _
  by_cases hx : x = 0
  · subst hx
    simp only [fCKS, div_zero]
    rw [eval_chebSum]
    symm
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro j _
    rw [Chebyshev.T_eval_zero_of_odd ℝ ⟨(j : ℤ), rfl⟩, mul_zero]
  · unfold fCKS
    rw [← x_mul_eval_chebSum b x]
    field_simp

/-! ### `chebSum`: the value, degree, parity and size -/

/-- For `b = 0` every bracket is empty. -/
theorem chebSum_zero_left (n : ℕ) : chebSum 0 n = 0 := by
  unfold chebSum
  simp [coeffCKS_eq_zero (Nat.zero_le _)]

/-- Terms beyond `j = b − 1` vanish. -/
theorem eval_chebSum_of_le {b n : ℕ} (h : b ≤ n) (x : ℝ) :
    (chebSum b n).eval x = (chebSum b b).eval x := by
  rw [eval_chebSum, eval_chebSum, ← Finset.sum_range_add_sum_Ico _ h]
  have : ∑ j ∈ Finset.Ico b n,
      (-1 : ℝ) ^ j * coeffCKS b j * (Chebyshev.T ℝ (2 * (j : ℤ) + 1)).eval x = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [coeffCKS_eq_zero (Finset.mem_Ico.mp hj).1]
    ring
  rw [this, add_zero]

/-- `|T_n(x)| ≤ 1` on `[−1, 1]`. -/
theorem abs_eval_T_le {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (n : ℤ) :
    |(Chebyshev.T ℝ n).eval x| ≤ 1 :=
  Chebyshev.abs_eval_T_real_le_one n (abs_le.mpr hx)

/-- The size of one term: `|(−1)^j [j] T_{2j+1}(x)| ≤ [j]` on `[−1, 1]`. -/
theorem abs_term_le (b j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(-1 : ℝ) ^ j * coeffCKS b j * (Chebyshev.T ℝ (2 * (j : ℤ) + 1)).eval x| ≤ coeffCKS b j := by
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (coeffCKS_nonneg b j)]
  exact mul_le_of_le_one_right (coeffCKS_nonneg b j) (abs_eval_T_le hx _)

/-- The tail beyond `n`: `|(77)(x) − chebSum b n (x)| ≤ 4 ∑_{n ≤ j < b} [j]` on `[−1, 1]` (90)–(91). -/
theorem abs_eval_sub_le {b n : ℕ} (h : n ≤ b) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(chebSum b b).eval x - (chebSum b n).eval x| ≤ 4 * ∑ j ∈ Finset.Ico n b, coeffCKS b j := by
  rw [eval_chebSum, eval_chebSum, ← Finset.sum_range_add_sum_Ico _ h, mul_add, add_sub_cancel_left,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  gcongr
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => abs_term_le b j hx)

/-- `|chebSum b n (x)| ≤ 2n` on `[−1, 1]`, since every bracket is at most `1/2`. -/
theorem abs_eval_chebSum_le (b n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(chebSum b n).eval x| ≤ 2 * n := by
  rw [eval_chebSum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h : |∑ j ∈ Finset.range n,
      (-1 : ℝ) ^ j * coeffCKS b j * (Chebyshev.T ℝ (2 * (j : ℤ) + 1)).eval x| ≤ n * (1 / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range n,
          |(-1 : ℝ) ^ j * coeffCKS b j * (Chebyshev.T ℝ (2 * (j : ℤ) + 1)).eval x|
        ≤ ∑ j ∈ Finset.range n, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun j _ => (abs_term_le b j hx).trans (coeffCKS_le_half b j)
      _ = n * (1 / 2) := by simp
  linarith

/-- The order of `chebSum b (m + 1)` is at most `2m + 1`. -/
theorem natDegree_chebSum_le (b m : ℕ) : (chebSum b (m + 1)).natDegree ≤ 2 * m + 1 := by
  unfold chebSum
  rw [show (4 : ℝ[X]) = Polynomial.C 4 from (map_ofNat Polynomial.C 4).symm]
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [Chebyshev.natDegree_T]
  have := Finset.mem_range.mp hj
  omega

/-- `chebSum b n` is an odd polynomial. -/
theorem isOddPoly_chebSum (b n : ℕ) : IsOddPoly (chebSum b n) := by
  intro k hk
  unfold chebSum
  rw [show (4 : ℝ[X]) = Polynomial.C 4 from (map_ofNat Polynomial.C 4).symm, coeff_C_mul,
    finsetSum_coeff]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
  rw [coeff_C_mul, QCertBench.APPROXERF.coeff_T_int _ k ?_, mul_zero]
  obtain ⟨m, hm⟩ := hk
  exact ⟨(j : ℤ) + m, by push_cast [hm]; ring⟩

/-! ### `CKS` Lemma 19 -/

/-- `4b e^{−j₀²/b} ≤ ε`: equality when `4b ≥ ε`, and `j₀ = 0` otherwise. -/
theorem four_mul_exp_le {b : ℕ} (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    4 * b * Real.exp (-(j0 b ε) ^ 2 / b) ≤ ε := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  rcases le_or_gt (4 * (b : ℝ)) ε with h | h
  · have : Real.exp (-(j0 b ε) ^ 2 / b) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := sq_nonneg (j0 b ε)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hbpos.le
    nlinarith
  · have hlog : 0 < Real.log (4 * b / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
    have hj : j0 b ε ^ 2 = b * Real.log (4 * b / ε) := Real.sq_sqrt (by positivity)
    rw [hj, show -((b : ℝ) * Real.log (4 * b / ε)) / b = -Real.log (4 * b / ε) by field_simp,
      Real.exp_neg, Real.exp_log (by positivity), inv_div]
    field_simp
    rfl

/-- (90)–(91): for `b ≥ 1`, `ε > 0` and any truncation index `n > j₀`, the truncation is `ε`-close to `f`
on `[−1, 1]`. -/
theorem tail_le {b : ℕ} (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : j0 b ε < n) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |fCKS b x - (chebSum b n).eval x| ≤ ε := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  rw [lemma18 b x hx]
  rcases le_or_gt b n with hbn | hnb
  · rw [eval_chebSum_of_le hbn, sub_self, abs_zero]
    exact hε.le
  have hj0 : 0 ≤ j0 b ε := Real.sqrt_nonneg _
  calc |(chebSum b b).eval x - (chebSum b n).eval x|
      ≤ 4 * ∑ j ∈ Finset.Ico n b, coeffCKS b j := abs_eval_sub_le hnb.le hx
    _ ≤ 4 * ∑ j ∈ Finset.Ico n b, Real.exp (-(j0 b ε) ^ 2 / b) := by
        gcongr with j hj
        refine (coeffCKS_le_exp hb j).trans ?_
        rw [Real.exp_le_exp]
        have hjn : (n : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
        have : j0 b ε ^ 2 ≤ (j : ℝ) ^ 2 := by nlinarith
        exact div_le_div_of_nonneg_right (by linarith) hbpos.le
    _ = 4 * (b - n : ℕ) * Real.exp (-(j0 b ε) ^ 2 / b) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        ring
    _ ≤ 4 * b * Real.exp (-(j0 b ε) ^ 2 / b) := by
        gcongr
        exact_mod_cast Nat.sub_le b n
    _ ≤ ε := four_mul_exp_le hb hε

theorem lemma19 : Lemma19 := by
  refine ⟨fun b ε hε => ⟨natDegree_chebSum_le b _, fun x hx => ?_⟩, ⟨5, fun b ε hε => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [fCKS, chebSum_zero_left, hε.le]
    · exact tail_le hb hε (by push_cast; exact Nat.lt_floor_add_one _) hx
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [chebSum_zero_left]
    have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
    set M := max 1 (Real.log (b / ε)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hbM : 1 ≤ (b : ℝ) * M := by
      have : (1 : ℝ) ≤ b := by exact_mod_cast hb
      nlinarith
    have hsq1 : 1 ≤ Real.sqrt ((b : ℝ) * M) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hbM
    -- `log(4b/ε) ≤ 3M ≤ 4M`
    have hlog : Real.log (4 * b / ε) ≤ 4 * M := by
      rw [show (4 : ℝ) * b / ε = 4 * (b / ε) by ring, Real.log_mul (by norm_num) (by positivity),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      have := le_max_right 1 (Real.log (b / ε))
      push_cast
      linarith
    have hj : j0 b ε ≤ 2 * Real.sqrt ((b : ℝ) * M) := by
      unfold j0
      calc Real.sqrt (b * Real.log (4 * b / ε)) ≤ Real.sqrt (4 * ((b : ℝ) * M)) := by
            apply Real.sqrt_le_sqrt
            nlinarith
        _ = 2 * Real.sqrt ((b : ℝ) * M) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
    have hfl : (⌊j0 b ε⌋₊ : ℝ) ≤ j0 b ε := Nat.floor_le (Real.sqrt_nonneg _)
    have hdeg : ((chebSum b (⌊j0 b ε⌋₊ + 1)).natDegree : ℝ) ≤ 2 * ⌊j0 b ε⌋₊ + 1 := by
      exact_mod_cast natDegree_chebSum_le b _
    linarith

/-! ### `GSLW` Lemma 40 -/

/-- `[−1, 1] ∖ (−1/κ, 1/κ) = D_κ`. -/
theorem mem_domainD_of_mem {κ x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1 \ Set.Ioo (-(1 / κ)) (1 / κ)) :
    x ∈ domainD (κ * 1) := by
  rw [mul_one]
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  rcases le_or_gt x (-(1 / κ)) with h | h
  · exact Or.inl ⟨h1, h⟩
  · exact Or.inr ⟨not_lt.mp fun h' => h3 ⟨h, h'⟩, h2⟩

theorem lemma40 : Lemma40 := by
  refine ⟨28, fun κ ε hκ hε hε2 => ?_⟩
  have hκ0 : 0 < κ := by linarith
  set L := Real.log (κ / ε) with hL
  set b := bOf κ ε with hbdef
  set J := JOf κ ε with hJdef
  have hu : 2 ≤ κ / ε := by rw [le_div_iff₀ hε]; linarith
  have hlog2 := Real.log_two_gt_d9
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hu
  have hLpos : 0 < L := by linarith
  have hκL : L ≤ κ * L := le_mul_of_one_le_left hLpos.le hκ.le
  have hκ2 : 1 ≤ κ ^ 2 := by nlinarith
  have hbge : κ ^ 2 * L ≤ b := Nat.le_ceil _
  have hblt : (b : ℝ) < κ ^ 2 * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb1 : 1 ≤ b := Nat.one_le_ceil_iff.mpr (by positivity)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb1
  -- `b ≤ 3κ²L`, `log(4b/ε) ≤ 7L`, `j₀ ≤ 5κL`
  have hb3 : (b : ℝ) ≤ 3 * κ ^ 2 * L := by nlinarith
  have hLu : L ≤ κ / ε := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h4b : 4 * (b : ℝ) / ε ≤ (κ / ε) ^ 7 := by
    have hε1 : ε ≤ 1 := by linarith
    have hu4 : (16 : ℝ) ≤ (κ / ε) ^ 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ (κ / ε) ^ 4 := by gcongr
    have hk2 : κ ^ 2 / ε ≤ (κ / ε) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hε (by positivity)]
      have hεε : ε ^ 2 ≤ ε := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hεε (sq_nonneg κ)]
    calc 4 * (b : ℝ) / ε ≤ 4 * (3 * κ ^ 2 * (κ / ε)) / ε := by gcongr; nlinarith
      _ = 12 * (κ ^ 2 / ε) * (κ / ε) := by ring
      _ ≤ 12 * (κ / ε) ^ 2 * (κ / ε) := by gcongr
      _ ≤ 16 * (κ / ε) ^ 3 := by nlinarith [pow_pos (show 0 < κ / ε by positivity) 3]
      _ ≤ (κ / ε) ^ 4 * (κ / ε) ^ 3 := by gcongr
      _ = (κ / ε) ^ 7 := by ring
  have hlog4b : Real.log (4 * b / ε) ≤ 7 * L := by
    calc Real.log (4 * b / ε) ≤ Real.log ((κ / ε) ^ 7) := Real.log_le_log (by positivity) h4b
      _ = 7 * L := by rw [Real.log_pow]; push_cast; ring
  have hlog4pos : 0 < Real.log (4 * b / ε) :=
    Real.log_pos (by rw [lt_div_iff₀ hε]; linarith [show (1 : ℝ) ≤ b by exact_mod_cast hb1])
  have hj0 : j0 b ε ≤ 5 * (κ * L) := by
    unfold j0
    calc Real.sqrt (b * Real.log (4 * b / ε)) ≤ Real.sqrt ((5 * (κ * L)) ^ 2) := by
          apply Real.sqrt_le_sqrt
          have : (b : ℝ) * Real.log (4 * b / ε) ≤ 3 * κ ^ 2 * L * (7 * L) :=
            mul_le_mul hb3 hlog4b hlog4pos.le (by positivity)
          nlinarith
      _ = 5 * (κ * L) := Real.sqrt_sq (by positivity)
  have hj0pos : 0 < j0 b ε := Real.sqrt_pos.mpr (by positivity)
  have hJ1 : 1 ≤ J := Nat.one_le_ceil_iff.mpr hj0pos
  have hJlt : (J : ℝ) < j0 b ε + 1 := Nat.ceil_lt_add_one hj0pos.le
  have hJ : (J : ℝ) ≤ 7 * (κ * L) := by nlinarith
  have hJ1' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  refine ⟨fCKS_neg' b, fun x hx => ?_, isOddPoly_chebSum _ _, ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · exact lemma17 κ 1 ε hκ0 one_pos hε b (by simpa only [mul_one] using hbge)
      x (mem_domainD_of_mem hx)
  · have hdeg : ((gOf κ ε).natDegree : ℝ) ≤ 2 * J + 1 := by
      exact_mod_cast natDegree_chebSum_le b J
    nlinarith
  · exact tail_le hb1 hε (by
      show j0 b ε < ((⌈j0 b ε⌉₊ + 1 : ℕ) : ℝ)
      push_cast
      linarith [Nat.le_ceil (j0 b ε)]) hx
  · have h := abs_eval_chebSum_le b (J + 1) hx
    push_cast at h
    unfold gOf
    linarith
  · nlinarith
where
  fCKS_neg' (b : ℕ) (x : ℝ) : fCKS b (-x) = -fCKS b x := by simp [fCKS, div_neg]

end

end QCertBench.APPROXINV
