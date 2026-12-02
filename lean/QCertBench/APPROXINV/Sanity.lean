import QCertBench.APPROXINV.Main

/-!
# APPROXINV: sanity checks (not part of the proof)

* The hypotheses can hold: `CKS` Lemma 17 at `κ = 2`, `d = 1`, `ε = 1/2`, `b = 6`, `x = 1`
  (`lemma17_hyps`); `GSLW` Lemma 40 at `κ = 2`, `ε = 1/4`, where `b = 9` and `J = 7` (`lemma40_b`,
  `lemma40_J`); `GSLW` Corollary 69 on its whole range, where the target `(3/4)(δ/x)` is at most `3/4` in
  absolute value on `[−1, 1] ∖ [−δ, δ]` (`corollary69_target_le`), so the bound `|P| ≤ 1` does not clash with
  it, and the zero polynomial is excluded (`corollary69_zero_excluded`).
* `CKS` (77) at `b = 1, 2, 3` against the direct expansion of `(1 − (1 − x²)^b)/x`: `chebSum_one`,
  `chebSum_two`, `chebSum_three`, `fCKS_three`; the instance at `b = 3` is odd (`isOddPoly_chebSum_three`), and
  so is `f` (`fCKS_neg`).
* `CKS` Lemma 19's truncation at `b = 9`, `ε = 1/4` keeps the terms `j ≤ 6` of `j < 9`
  (`lemma19_floor`, so (88) has order at most 13).
* **APPROXINV-3.** `CKS` Lemma 19's order `O(√(b log(b/ε)))` is false with a uniform constant
  (`printed_lemma19_order_false`, at `b = 1`, `ε = 1`).
* **APPROXINV-1, -2.** `GSLW`'s proof of Corollary 69 takes `B = 1` in Theorem 68, but with its
  `r_j = 1 − δ`, `δ_j = δ/2` the Taylor coefficients of `(3/4)(δ/x)` around `±1` have weight
  `∑_k (r_j + δ_j)^k |a_k| = 3/2` (`corollary69_printed_weight`); and Theorem 68 allows only
  `ε ≤ 1/(2BJ) = 1/4` at `B = 1`, `J = 2`, below the corollary's `ε = 1/2` (`corollary69_printed_eps`).

Added with the proof (2026-11-06): instances of the main theorem, `CKS` Lemma 19 at `b = 9`, `ε = 1/4`
(`lemma19_at_nine`), `GSLW` Lemma 40 at `κ = 2`, `ε = 1/4` (`lemma40_at_two`), Corollary 69 at
`ε = δ = 1/2` (`corollary69_at_half`), and `f(x) → 0 = f(0)` as `x → 0` (`fCKS_tendsto_zero`, R5).
-/

namespace QCertBench.APPROXINV

open Polynomial QCertBench.QSPCHAR

noncomputable section

/-! ### Chebyshev polynomials and coefficients used below -/

theorem T_three : Chebyshev.T ℝ 3 = 4 * X ^ 3 - 3 * X := by
  have h := Chebyshev.T_add_two ℝ 1
  norm_num at h
  rw [h, Chebyshev.T_two]
  ring

theorem T_five : Chebyshev.T ℝ 5 = 16 * X ^ 5 - 20 * X ^ 3 + 5 * X := by
  have h := Chebyshev.T_add_two ℝ 3
  have h4 := Chebyshev.T_add_two ℝ 2
  norm_num at h h4
  rw [h, h4, T_three, Chebyshev.T_two]
  ring

/-! ### `CKS` Lemma 17 -/

/-- Lemma 17's hypotheses at `κ = 2`, `d = 1`, `ε = 1/2`, `b = 6`: `(κd)² log(κd/ε) = 4 log 4 ≤ 6`, and
`1 ∈ D_2`. -/
theorem lemma17_hyps :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧
      ((2 : ℝ) * 1) ^ 2 * Real.log (2 * 1 / (1 / 2)) ≤ ((6 : ℕ) : ℝ) ∧ (1 : ℝ) ∈ domainD (2 * 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have h4 : Real.log (2 * 1 / (1 / 2)) = 2 * Real.log 2 := by
      rw [show (2 : ℝ) * 1 / (1 / 2) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h4]
    have := Real.log_two_lt_d9
    push_cast
    nlinarith
  · right
    constructor <;> norm_num

/-! ### `CKS` Lemma 18 at small `b` -/

theorem coeffCKS_one_zero : coeffCKS 1 0 = 1 / 4 := by
  simp [coeffCKS]
  norm_num

theorem coeffCKS_two_zero : coeffCKS 2 0 = 5 / 16 := by
  simp [coeffCKS, Finset.sum_Icc_succ_top, Nat.choose]
  norm_num

theorem coeffCKS_two_one : coeffCKS 2 1 = 1 / 16 := by
  simp [coeffCKS, Nat.choose]
  norm_num

theorem coeffCKS_three_zero : coeffCKS 3 0 = 11 / 32 := by
  simp [coeffCKS, Finset.sum_Icc_succ_top, Nat.choose]
  norm_num

theorem coeffCKS_three_one : coeffCKS 3 1 = 7 / 64 := by
  simp [coeffCKS, Finset.sum_Icc_succ_top, Nat.choose]
  norm_num

theorem coeffCKS_three_two : coeffCKS 3 2 = 1 / 64 := by
  simp [coeffCKS, Nat.choose]
  norm_num

/-- (77) at `b = 1`: `4 · (1/4) T₁ = x`, and `(1 − (1 − x²))/x = x`. -/
theorem chebSum_one : chebSum 1 1 = X := by
  simp only [chebSum, Finset.sum_range_succ, Finset.sum_range_zero, coeffCKS_one_zero]
  norm_num
  apply Polynomial.funext
  intro x
  simp only [eval_mul, eval_C, eval_X, eval_ofNat]
  ring

/-- (77) at `b = 2`: `4((5/16) T₁ − (1/16) T₃) = 2x − x³ = (1 − (1 − x²)²)/x`. -/
theorem chebSum_two : chebSum 2 2 = 2 * X - X ^ 3 := by
  simp only [chebSum, Finset.sum_range_succ, Finset.sum_range_zero, coeffCKS_two_zero,
    coeffCKS_two_one]
  norm_num
  rw [T_three]
  apply Polynomial.funext
  intro x
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_ofNat, eval_neg]
  ring

/-- (77) at `b = 3`: `4((11/32) T₁ − (7/64) T₃ + (1/64) T₅) = 3x − 3x³ + x⁵`. -/
theorem chebSum_three : chebSum 3 3 = 3 * X - 3 * X ^ 3 + X ^ 5 := by
  simp only [chebSum, Finset.sum_range_succ, Finset.sum_range_zero, coeffCKS_three_zero,
    coeffCKS_three_one, coeffCKS_three_two]
  norm_num
  rw [T_three, T_five]
  apply Polynomial.funext
  intro x
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_ofNat, eval_neg]
  ring

/-- The direct expansion at `b = 3`: `(1 − (1 − x²)³)/x = 3x − 3x³ + x⁵` for `x ≠ 0`, which is (77) at
`b = 3` by `chebSum_three`. -/
theorem fCKS_three (x : ℝ) (hx : x ≠ 0) : fCKS 3 x = 3 * x - 3 * x ^ 3 + x ^ 5 := by
  unfold fCKS
  field_simp
  ring

/-- The instance at `b = 3` is an odd polynomial. -/
theorem isOddPoly_chebSum_three : IsOddPoly (chebSum 3 3) := by
  rw [chebSum_three]
  intro n hn
  have h1 : n ≠ 1 := by rintro rfl; norm_num at hn
  have h3 : n ≠ 3 := by rintro rfl; norm_num at hn
  have h5 : n ≠ 5 := by rintro rfl; norm_num at hn
  have e3 : (3 : ℝ[X]) = C 3 := (map_ofNat C 3).symm
  rw [e3]
  simp [coeff_X, coeff_X_pow, coeff_C_mul, h1, h3, h5, eq_comm]

/-- `f` of (74) is odd, for every `b`. -/
theorem fCKS_neg (b : ℕ) (x : ℝ) : fCKS b (-x) = -fCKS b x := by
  simp [fCKS, div_neg]

/-! ### `CKS` Lemma 19 and `GSLW` Lemma 40 at explicit parameters -/

theorem log_144 : 4 < Real.log 144 ∧ Real.log 144 < 5 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h := Real.exp_one_lt_d9
    have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    have h0 : 0 < Real.exp 1 := Real.exp_pos 1
    calc Real.exp 1 ^ 4 < 2.7182818286 ^ 4 := by gcongr
      _ < 144 := by norm_num
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.exp_one_gt_d9
    have e : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (144 : ℝ) < 2.7182818283 ^ 5 := by norm_num
      _ < Real.exp 1 ^ 5 := by gcongr

/-- `6 < j₀ < 7` at `b = 9`, `ε = 1/4`: `j₀ = √(9 log 144)`. -/
theorem j0_nine : 6 < j0 9 (1 / 4) ∧ j0 9 (1 / 4) < 7 := by
  have h144 : (9 : ℝ) * Real.log (4 * 9 / (1 / 4)) = 9 * Real.log 144 := by norm_num
  have hl := log_144
  unfold j0
  rw [show ((9 : ℕ) : ℝ) = 9 by norm_num, h144]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

/-- `CKS` Lemma 19 at `b = 9`, `ε = 1/4`: the truncation (88) keeps the terms `j ≤ ⌊j₀⌋ = 6` of the nine
terms of (77), so its order is at most `13 < 2b − 1 = 17`. -/
theorem lemma19_floor : ⌊j0 9 (1 / 4)⌋₊ = 6 := by
  have hj := j0_nine
  rw [Nat.floor_eq_iff (by linarith)]
  constructor <;> push_cast <;> linarith

/-- `GSLW` Lemma 40 at `κ = 2`, `ε = 1/4`: `b = ⌈4 log 8⌉ = 9`. -/
theorem lemma40_b : bOf 2 (1 / 4) = 9 := by
  unfold bOf
  rw [Nat.ceil_eq_iff (by norm_num)]
  have h8 : Real.log (2 / (1 / 4)) = 3 * Real.log 2 := by
    rw [show (2 : ℝ) / (1 / 4) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [h8]
  have := Real.log_two_gt_d9
  have := Real.log_two_lt_d9
  constructor <;> norm_num <;> linarith

/-- `GSLW` Lemma 40 at `κ = 2`, `ε = 1/4`: `J = ⌈√(9 log 144)⌉ = 7`, so `g` is `chebSum 9 8`, of degree at
most `15`. -/
theorem lemma40_J : JOf 2 (1 / 4) = 7 := by
  unfold JOf
  rw [lemma40_b]
  have hj := j0_nine
  rw [Nat.ceil_eq_iff (by norm_num)]
  constructor <;> push_cast <;> linarith

/-! ### APPROXINV-3: the printed order of `CKS` Lemma 19 -/

theorem coeffCKS_one_one : coeffCKS 1 1 = 0 := by
  simp [coeffCKS]

theorem floor_j0_one_one : ⌊j0 1 1⌋₊ = 1 := by
  have h4 : Real.log (4 * ((1 : ℕ) : ℝ) / 1) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) * ((1 : ℕ) : ℝ) / 1 = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  have hj : 1 ≤ j0 1 1 ∧ j0 1 1 < 2 := by
    unfold j0
    rw [h4]
    constructor
    · rw [Real.le_sqrt (by norm_num) (by push_cast; nlinarith)]; push_cast; nlinarith
    · rw [Real.sqrt_lt' (by norm_num)]; push_cast; nlinarith
  rw [Nat.floor_eq_iff (by linarith)]
  constructor <;> push_cast <;> linarith

/-- (88) at `b = 1`, `ε = 1`: `g = x`. -/
theorem chebSum_one_two : chebSum 1 2 = X := by
  simp only [chebSum, Finset.sum_range_succ, Finset.sum_range_zero, coeffCKS_one_zero,
    coeffCKS_one_one]
  norm_num
  apply Polynomial.funext
  intro x
  simp only [eval_mul, eval_C, eval_X, eval_ofNat]
  ring

/-- **APPROXINV-3.** `CKS` Lemma 19 with the printed order `O(√(b log(b/ε)))` as a uniform constant, in
place of the statement's `O(√(b max(1, log(b/ε))))`, is false: at `b = 1`, `ε = 1` the truncation is
`g = x`, of order `1`, while `√(b log(b/ε)) = 0`. -/
theorem printed_lemma19_order_false :
    ¬ ∃ C : ℝ, ∀ (b : ℕ) (ε : ℝ), 0 < ε →
      ((chebSum b (⌊j0 b ε⌋₊ + 1)).natDegree : ℝ) ≤ C * Real.sqrt (b * Real.log (b / ε)) := by
  rintro ⟨C, hC⟩
  have h := hC 1 1 one_pos
  rw [floor_j0_one_one, chebSum_one_two, natDegree_X] at h
  norm_num at h

/-! ### `GSLW` Corollary 69 -/

/-- The target `(3/4)(δ/x)` is at most `3/4` in absolute value on `[−1, 1] ∖ [−δ, δ]`. -/
theorem corollary69_target_le (δ : ℝ) (hδ : 0 < δ) (x : ℝ)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1 \ Set.Icc (-δ) δ) : |3 / 4 * (δ / x)| ≤ 3 / 4 := by
  have hxδ : δ < |x| := by
    by_contra h
    push Not at h
    exact hx.2 ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hx0 : 0 < |x| := lt_trans hδ hxδ
  have h1 : |δ / x| ≤ 1 := by rw [abs_div, abs_of_pos hδ, div_le_one hx0]; exact hxδ.le
  calc |3 / 4 * (δ / x)| = 3 / 4 * |δ / x| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    _ ≤ 3 / 4 * 1 := by gcongr
    _ = 3 / 4 := by ring

/-- At `ε = 1/4`, `δ = 1/2` the zero polynomial is excluded: at `x = 3/4` the target is `1/2`. -/
theorem corollary69_zero_excluded :
    (3 / 4 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 \ Set.Icc (-(1 / 2)) (1 / 2) ∧
      ¬ |(0 : ℝ[X]).eval (3 / 4) - 3 / 4 * ((1 / 2) / (3 / 4))| ≤ 1 / 4 := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, fun h => by norm_num at h⟩, ?_⟩
  norm_num [abs_of_pos]

/-- **APPROXINV-1.** With `GSLW`'s `r_j = 1 − δ`, `δ_j = δ/2`, the Taylor coefficients of `(3/4)(δ/x)`
around `±1` (`|a_k| = 3δ/4` for every `k`) have weight `∑_k (r_j + δ_j)^k |a_k| = 3/2`, so Theorem 68's
hypothesis fails at the printed `B = 1`, for every `δ ∈ (0, 1/2]`. -/
theorem corollary69_printed_weight (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∑' k : ℕ, ‖((3 * δ / 4 : ℝ) : ℂ)‖ * ((1 - δ) + δ / 2) ^ k = 3 / 2 := by
  have hn : ‖((3 * δ / 4 : ℝ) : ℂ)‖ = 3 * δ / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [hn, tsum_mul_left, tsum_geometric_of_lt_one (by linarith) (by linarith),
    show (1 : ℝ) - ((1 - δ) + δ / 2) = δ / 2 by ring, inv_div, div_mul_div_comm,
    div_eq_iff (by positivity)]
  ring

/-- **APPROXINV-2.** Theorem 68's range `ε ≤ 1/(2BJ)` at the printed `B = 1`, `J = 2` stops at `1/4`,
below Corollary 69's `ε = 1/2`. -/
theorem corollary69_printed_eps : (1 : ℝ) / (2 * 1 * 2) < 1 / 2 := by
  norm_num

/-! ### Instances of the main theorem (added with the proof) -/

/-- `CKS` Lemma 19 at `b = 9`, `ε = 1/4`: the truncation `g = chebSum 9 7` has order at most `13` and is
`1/4`-close to `f` on `[−1, 1]`. -/
theorem lemma19_at_nine :
    (chebSum 9 7).natDegree ≤ 13 ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |fCKS 9 x - (chebSum 9 7).eval x| ≤ 1 / 4 := by
  obtain ⟨h1, -⟩ := statement.lemma19
  obtain ⟨hdeg, hclose⟩ := h1 9 (1 / 4) (by norm_num)
  rw [lemma19_floor] at hdeg hclose
  exact ⟨hdeg, hclose⟩

/-- `GSLW` Lemma 40 at `κ = 2`, `ε = 1/4` (`b = 9`, `J = 7`): `g = chebSum 9 8` is odd, `1/4`-close to `f` on
`[−1, 1]`, and at most `4J = 28` in absolute value there. -/
theorem lemma40_at_two :
    IsOddPoly (chebSum 9 8) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |fCKS 9 x - (chebSum 9 8).eval x| ≤ 1 / 4) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(chebSum 9 8).eval x| ≤ 28 := by
  obtain ⟨C, hC⟩ := statement.lemma40
  obtain ⟨-, -, hodd, -, hclose, hbound, -⟩ := hC 2 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hg : gOf 2 (1 / 4) = chebSum 9 8 := by
    unfold gOf
    rw [lemma40_b, lemma40_J]
  rw [hg] at hodd hclose hbound
  rw [lemma40_b] at hclose
  rw [lemma40_J] at hbound
  refine ⟨hodd, hclose, fun x hx => ?_⟩
  have := hbound x hx
  norm_num at this
  exact this

/-- `GSLW` Corollary 69 at `ε = δ = 1/2`. -/
theorem corollary69_at_half :
    ∃ C : ℝ, ∃ P : ℝ[X], IsOddPoly P ∧
      (P.natDegree : ℝ) ≤ C * (1 / (1 / 2) * Real.log (1 / (1 / 2))) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1 \ Set.Icc (-(1 / 2)) (1 / 2), |P.eval x - 3 / 4 * ((1 / 2) / x)| ≤ 1 / 2) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1 := by
  obtain ⟨C, hC⟩ := statement.corollary69
  exact ⟨C, hC (1 / 2) (1 / 2) (by norm_num) le_rfl (by norm_num) le_rfl⟩

/-- R5: `f(x) → 0` as `x → 0`, so Lean's value `f(0) = 0` is the limit that `CKS` mean by "well-defined as
`x → 0`". -/
theorem fCKS_tendsto_zero (b : ℕ) : Filter.Tendsto (fCKS b) (nhds 0) (nhds (fCKS b 0)) := by
  have h : fCKS b =ᶠ[nhds 0] fun x => (chebSum b b).eval x := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hx
    exact statement.lemma18 b x hx
  rw [Filter.tendsto_congr' h, statement.lemma18 b 0 ⟨by norm_num, by norm_num⟩]
  exact (chebSum b b).continuous.tendsto 0

end

end QCertBench.APPROXINV
