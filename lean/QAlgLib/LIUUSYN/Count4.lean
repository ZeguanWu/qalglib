import QAlgLib.LIUUSYN.Arith3
import QAlgLib.LIUUSYN.Common2

/-!
# LIUUSYN, part 4: the resource count (proof)

The arithmetic of App. E3 "Resource bounds" (pp. 24–25), `N = 2^n`, `D = 2^β`, `b = 2^τ`,
`L = n + log₂(1/ε)`, `B` of (E1):
* `sum_aL_le`, `sum_sqrt_aL_le`: "`∑_l √a_l, ∑_l a_l = O(1)`" (p. 25).
* `eventually_wordLength_le`: `B ≤ 4n` for large `n` ("`B = O(n)`", p. 24).
* `level_main_le`, `level_b2_le`: "Balancing these terms with `b = Θ(N^{3/7}L^{2/7})` gives
  `O(n²N^{8/7}L^{3/7})`" (p. 25).
* `b2_le_level`, `b2_le_corr`: `b² = O(N)` in both regimes (p. 25: "using `L ≤ N^{1/4}`", "either
  `D = N` and `b = 1`, or `b²B ≤ N²B/(n⁴L⁴) = O(N√n)` by the definition of `L₀`").
* `corr_theta`: "Eq. (E12) gives `eα_j/2 ≤ Cn²N^{3−2j} < 1` and `log(2/(eα_j)) = Ω((j−1)n)`"
  (p. 25; corrections counted here from `0`).
* `log_delta_le`, `logb_eta_le`, `catalyst_log_le`, `phase_log_le`: `log(1/δ) = O(L)` (p. 24),
  each rotation `O(L)` (p. 24), the catalyst `O(nL)` and the phase `O(L)` (p. 25).
* `level_q`, `level_T`, `levels_T`: (E13) and the sum over the levels (pp. 24–25).
* `corr_queries`, `corr_T`: the corrections (p. 25).
-/

namespace QAlgLib.LIUUSYN

open Finset

noncomputable section

/-! ## The level weights -/

lemma sqrt_pow' {x : ℝ} (hx : 0 ≤ x) (l : ℕ) : Real.sqrt (x ^ l) = Real.sqrt x ^ l := by
  have h : x ^ l = (Real.sqrt x ^ l) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx]
  rw [h, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)]

/-- **`∑_l a_l = O(1)`** (p. 25): `∑_{l<k} a_l ≤ 9`. -/
lemma sum_aL_le (k : ℕ) : ∑ l ∈ range k, aL l ≤ 9 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [sum_range_succ']
  have h1 : ∑ l ∈ range k, aL (l + 1) ≤ 2 := by
    calc ∑ l ∈ range k, aL (l + 1) = ∑ l ∈ range k, (1 / (2 : ℝ)) ^ l := by
          refine sum_congr rfl fun l _ => ?_
          rw [aL_succ_eq, one_div_pow]
      _ ≤ 2 := sum_geometric_two_le k
  have h0 : aL 0 = 2 * Real.pi := rfl
  have := Real.pi_lt_d2
  linarith

/-- **`∑_l √a_l = O(1)`** (p. 25): `∑_{l<k} √a_l ≤ 7`. -/
lemma sum_sqrt_aL_le (k : ℕ) : ∑ l ∈ range k, Real.sqrt (aL l) ≤ 7 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [sum_range_succ']
  set r := Real.sqrt (1 / 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hr1 : r ≤ 3 / 4 := by nlinarith
  have h1 : ∑ l ∈ range k, Real.sqrt (aL (l + 1)) ≤ 4 := by
    calc ∑ l ∈ range k, Real.sqrt (aL (l + 1)) = ∑ l ∈ Ico 0 k, r ^ l := by
          rw [range_eq_Ico]
          refine sum_congr rfl fun l _ => ?_
          rw [aL_succ_eq, ← one_div_pow, sqrt_pow' (by norm_num)]
      _ ≤ r ^ 0 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 (by linarith)
      _ ≤ 4 := by
          rw [pow_zero, div_le_iff₀ (by linarith)]
          linarith
  have h0 : Real.sqrt (aL 0) ≤ 3 := by
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h9]
    apply Real.sqrt_le_sqrt
    have := Real.pi_lt_d2
    show 2 * Real.pi ≤ 9
    linarith
  linarith

/-! ## The word length -/

/-- **`B = O(n)`** (p. 24, "with `B = O(n)`"): `B ≤ 4n` for large `n`. -/
lemma eventually_wordLength_le : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → wordLength cA n ≤ 4 * n := by
  obtain ⟨n₁, hn₁⟩ := eventually_sq_le (368640 * cA)
  refine ⟨max 1 n₁, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hcA := one_le_cA
  have hlog := log_eight_le n
  have hlog0 := log_eight_pos n
  have hpi : Real.pi ^ 2 < 10 := by
    have := Real.pi_lt_d2
    have := Real.pi_pos
    nlinarith
  unfold wordLength
  set X := 9216 * Real.pi ^ 2 * cA * Real.log (8 * 2 ^ n) with hX
  have hX0 : 0 < X := by positivity
  have hXle : X ≤ 2 ^ n := by
    have h0 : 9216 * Real.pi ^ 2 * cA ≤ 9216 * 10 * cA := by nlinarith
    have h1 : X ≤ 9216 * 10 * cA * ((n : ℝ) + 3) :=
      calc X = 9216 * Real.pi ^ 2 * cA * Real.log (8 * 2 ^ n) := rfl
        _ ≤ 9216 * 10 * cA * Real.log (8 * 2 ^ n) := mul_le_mul_of_nonneg_right h0 hlog0.le
        _ ≤ 9216 * 10 * cA * ((n : ℝ) + 3) := mul_le_mul_of_nonneg_left hlog (by positivity)
    have h2 : 9216 * 10 * cA * ((n : ℝ) + 3) ≤ 368640 * cA * (n : ℝ) ^ 2 := by
      have : (n : ℝ) + 3 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h3 := hn₁ n (le_trans (le_max_right _ _) hn)
    have h4 := sqrt_pow_le_pow n
    linarith
  have hlogb : Real.logb 2 X ≤ n := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hX0, Real.rpow_natCast]
    exact hXle
  have hceil : ⌈Real.logb 2 X⌉₊ ≤ n := Nat.ceil_le.2 hlogb
  omega

/-! ## The block size -/

lemma yBlk_pow7 {N L : ℝ} (hN : 0 ≤ N) (hL : 0 ≤ L) :
    (N ^ ((8 : ℝ) / 7) * L ^ ((3 : ℝ) / 7)) ^ 7 = N ^ 8 * L ^ 3 := by
  rw [mul_pow, ← Real.rpow_natCast (N ^ ((8 : ℝ) / 7)), ← Real.rpow_mul hN,
    ← Real.rpow_natCast (L ^ ((3 : ℝ) / 7)), ← Real.rpow_mul hL]
  norm_num

/-- `y = N^{8/7}L^{3/7}` and `x = N^{3/7}L^{2/7}` have `y² = x³N`. -/
lemma yBlk_sq {N L : ℝ} (hN : 0 ≤ N) (hL : 0 ≤ L) :
    (N ^ ((8 : ℝ) / 7) * L ^ ((3 : ℝ) / 7)) ^ 2 =
      (N ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7)) ^ 3 * N := by
  have hx0 : 0 ≤ N ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) :=
    mul_nonneg (Real.rpow_nonneg hN _) (Real.rpow_nonneg hL _)
  have hy0 : 0 ≤ N ^ ((8 : ℝ) / 7) * L ^ ((3 : ℝ) / 7) :=
    mul_nonneg (Real.rpow_nonneg hN _) (Real.rpow_nonneg hL _)
  refine (pow_left_inj₀ (pow_nonneg hy0 2) (mul_nonneg (pow_nonneg hx0 3) hN)
    (by norm_num : (7 : ℕ) ≠ 0)).1 ?_
  have e1 : ((N ^ ((8 : ℝ) / 7) * L ^ ((3 : ℝ) / 7)) ^ 2) ^ 7 = (N ^ 8 * L ^ 3) ^ 2 := by
    rw [← pow_mul, mul_comm 2 7, pow_mul, yBlk_pow7 hN hL]
  have e2 : ((N ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7)) ^ 3 * N) ^ 7 =
      (N ^ 3 * L ^ 2) ^ 3 * N ^ 7 := by
    rw [mul_pow, ← pow_mul, mul_comm 3 7, pow_mul, xBlk_pow7 hN hL]
  rw [e1, e2]
  ring

/-- **The level regime, first term** (p. 25: "Balancing these terms with `b = Θ(N^{3/7}L^{2/7})`
gives `O(n²N^{8/7}L^{3/7})`"): `ND^{1/4}√L ≤ 2N^{8/7}L^{3/7}` when `b ≥ N^{3/7}L^{2/7}/2`. -/
lemma level_main_le {n β τ : ℕ} (hβτ : β + τ = n) {L : ℝ} (hL : 0 < L)
    (hτ : 1 / 2 * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) ≤ 2 ^ τ) :
    (2 : ℝ) ^ n * Real.sqrt (Real.sqrt (2 ^ β) * L) ≤
      2 * (((2 : ℝ) ^ n) ^ ((8 : ℝ) / 7) * L ^ ((3 : ℝ) / 7)) := by
  have hDb : (2 : ℝ) ^ β * 2 ^ τ = 2 ^ n := by rw [← pow_add, hβτ]
  set N : ℝ := (2 : ℝ) ^ n with hN
  set D : ℝ := (2 : ℝ) ^ β with hD
  set b : ℝ := (2 : ℝ) ^ τ with hb
  have hN0 : 0 < N := by positivity
  have hD0 : 0 < D := by positivity
  set x := N ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) with hx
  set y := N ^ ((8 : ℝ) / 7) * L ^ ((3 : ℝ) / 7) with hy
  have hx0 : 0 < x := mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hL _)
  have hy0 : 0 ≤ y := (mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hL _)).le
  have hx7 : x ^ 7 = N ^ 3 * L ^ 2 := xBlk_pow7 hN0.le hL.le
  have hy2 : y ^ 2 = x ^ 3 * N := yBlk_sq hN0.le hL.le
  have hxb : x ≤ 2 * b := by
    have : 1 / 2 * N ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) = 1 / 2 * x := by rw [hx]; ring
    linarith
  have hDx : D * x ≤ 2 * N :=
    calc D * x ≤ D * (2 * b) := mul_le_mul_of_nonneg_left hxb hD0.le
      _ = 2 * N := by rw [← hDb]; ring
  have hs1 : Real.sqrt (Real.sqrt D * L) ^ 2 = Real.sqrt D * L := Real.sq_sqrt (by positivity)
  have hs2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0.le
  have hl0 : 0 ≤ N * Real.sqrt (Real.sqrt D * L) := by positivity
  rw [← pow_le_pow_iff_left₀ hl0 (mul_nonneg (by norm_num) hy0) (by norm_num : (4 : ℕ) ≠ 0)]
  have e1 : (N * Real.sqrt (Real.sqrt D * L)) ^ 4 = N ^ 4 * D * L ^ 2 :=
    calc (N * Real.sqrt (Real.sqrt D * L)) ^ 4 = N ^ 4 * (Real.sqrt (Real.sqrt D * L) ^ 2) ^ 2 := by
          ring
      _ = N ^ 4 * (Real.sqrt D ^ 2) * L ^ 2 := by rw [hs1]; ring
      _ = N ^ 4 * D * L ^ 2 := by rw [hs2]
  have e2 : (2 * y) ^ 4 = 16 * x ^ 6 * N ^ 2 :=
    calc (2 * y) ^ 4 = 16 * (y ^ 2) ^ 2 := by ring
      _ = 16 * x ^ 6 * N ^ 2 := by rw [hy2]; ring
  rw [e1, e2]
  have key : N ^ 4 * D * L ^ 2 * x ≤ 16 * x ^ 6 * N ^ 2 * x := by
    have e3 : 16 * x ^ 6 * N ^ 2 * x = 16 * N ^ 5 * L ^ 2 :=
      calc 16 * x ^ 6 * N ^ 2 * x = 16 * x ^ 7 * N ^ 2 := by ring
        _ = 16 * N ^ 5 * L ^ 2 := by rw [hx7]; ring
    rw [e3]
    have h5 : 0 ≤ N ^ 5 * L ^ 2 := by positivity
    calc N ^ 4 * D * L ^ 2 * x = N ^ 4 * L ^ 2 * (D * x) := by ring
      _ ≤ N ^ 4 * L ^ 2 * (2 * N) := mul_le_mul_of_nonneg_left hDx (by positivity)
      _ ≤ 16 * N ^ 5 * L ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right key hx0

/-- **The level regime, second term** (p. 25): `√D b² ≤ 3N^{8/7}L^{3/7}` when
`b ≤ 2N^{3/7}L^{2/7}`. -/
lemma level_b2_le {n β τ : ℕ} (hβτ : β + τ = n) {L : ℝ} (hL : 0 < L)
    (hτ : (2 : ℝ) ^ τ ≤ 2 * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7)) :
    Real.sqrt (2 ^ β) * ((2 : ℝ) ^ τ) ^ 2 ≤
      3 * (((2 : ℝ) ^ n) ^ ((8 : ℝ) / 7) * L ^ ((3 : ℝ) / 7)) := by
  have hDb : (2 : ℝ) ^ β * 2 ^ τ = 2 ^ n := by rw [← pow_add, hβτ]
  set N : ℝ := (2 : ℝ) ^ n with hN
  set D : ℝ := (2 : ℝ) ^ β with hD
  set b : ℝ := (2 : ℝ) ^ τ with hb
  have hN0 : 0 < N := by positivity
  have hD0 : 0 < D := by positivity
  have hb0 : 0 < b := by positivity
  set x := N ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) with hx
  set y := N ^ ((8 : ℝ) / 7) * L ^ ((3 : ℝ) / 7) with hy
  have hx0 : 0 < x := mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hL _)
  have hy0 : 0 ≤ y := (mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hL _)).le
  have hy2 : y ^ 2 = x ^ 3 * N := yBlk_sq hN0.le hL.le
  have hbx : b ≤ 2 * x := by
    have : 2 * N ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) = 2 * x := by rw [hx]; ring
    linarith
  have hs2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0.le
  have hl0 : 0 ≤ Real.sqrt D * b ^ 2 := by positivity
  rw [← pow_le_pow_iff_left₀ hl0 (mul_nonneg (by norm_num) hy0) (by norm_num : (2 : ℕ) ≠ 0)]
  have e1 : (Real.sqrt D * b ^ 2) ^ 2 = b ^ 3 * N :=
    calc (Real.sqrt D * b ^ 2) ^ 2 = Real.sqrt D ^ 2 * b ^ 4 := by ring
      _ = D * b * b ^ 3 := by rw [hs2]; ring
      _ = b ^ 3 * N := by rw [hDb]; ring
  have e2 : (3 * y) ^ 2 = 9 * (x ^ 3 * N) := by rw [mul_pow, hy2]; norm_num
  rw [e1, e2]
  have hb3 : b ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ hb0.le hbx 3
  have h1 : b ^ 3 * N ≤ (2 * x) ^ 3 * N := mul_le_mul_of_nonneg_right hb3 hN0.le
  have h2 : 0 ≤ x ^ 3 * N := by positivity
  nlinarith

/-- In the level regime, `b² ≤ 4N` (p. 25: "using `L ≤ N^{1/4}`"). -/
lemma b2_le_level {n τ : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 ≤ L) (hreg : L ≤ bigL0 1 n)
    (hτ : (2 : ℝ) ^ τ ≤ 2 * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7)) :
    ((2 : ℝ) ^ τ) ^ 2 ≤ 4 * 2 ^ n := by
  have hxs := xBlk_le_sqrt hn hL hreg
  have hb : (2 : ℝ) ^ τ ≤ 2 * Real.sqrt ((2 : ℝ) ^ n) := by
    have : 2 * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) =
        2 * (((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7)) := by ring
    linarith
  have hb0 : (0 : ℝ) ≤ 2 ^ τ := by positivity
  calc ((2 : ℝ) ^ τ) ^ 2 ≤ (2 * Real.sqrt ((2 : ℝ) ^ n)) ^ 2 := pow_le_pow_left₀ hb0 hb 2
    _ = 4 * 2 ^ n := by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num

lemma bigL0_nonneg (n : ℕ) : 0 ≤ bigL0 1 n := by
  unfold bigL0
  have : (0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 4) := by positivity
  have : (0 : ℝ) ≤ (n : ℝ) ^ (-(7 : ℝ) / 8) := by positivity
  positivity

/-- `n⁷L₀⁸ = N²` for `c₀ = 1`. -/
lemma bigL0_pow8 {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) ^ 7 * bigL0 1 n ^ 8 = ((2 : ℝ) ^ n) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (((2 : ℝ) ^ n) ^ ((1 : ℝ) / 4)) ^ 8 = ((2 : ℝ) ^ n) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h2 : ((n : ℝ) ^ (-(7 : ℝ) / 8)) ^ 8 * (n : ℝ) ^ 7 = 1 := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-(7 : ℝ) / 8)) 8, ← Real.rpow_mul hn'.le,
      ← Real.rpow_natCast (n : ℝ) 7, ← Real.rpow_add hn']
    norm_num
  unfold bigL0
  rw [one_mul, mul_pow, h1]
  calc (n : ℝ) ^ 7 * (((2 : ℝ) ^ n) ^ 2 * ((n : ℝ) ^ (-(7 : ℝ) / 8)) ^ 8)
      = ((2 : ℝ) ^ n) ^ 2 * (((n : ℝ) ^ (-(7 : ℝ) / 8)) ^ 8 * (n : ℝ) ^ 7) := by ring
    _ = ((2 : ℝ) ^ n) ^ 2 := by rw [h2, mul_one]

/-- In the corrections-only regime, `b² ≤ N` (p. 25: "either `D = N` and `b = 1`, or
`b²B ≤ N²B/(n⁴L⁴) = O(N√n)` by the definition of `L₀`"): `D ≥ √N`. -/
lemma b2_le_corr {n β τ : ℕ} (hβτ : β + τ = n) (hn : 1 ≤ n) {L : ℝ} (hreg : bigL0 1 n < L)
    (hmin : min ((2 : ℝ) ^ n) ((n : ℝ) ^ 2 * L ^ 2) ≤ 2 ^ β) :
    ((2 : ℝ) ^ τ) ^ 2 ≤ 2 ^ n := by
  have hDb : (2 : ℝ) ^ β * 2 ^ τ = 2 ^ n := by rw [← pow_add, hβτ]
  set N : ℝ := (2 : ℝ) ^ n with hN
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 := bigL0_nonneg n
  have h8 : N ^ 2 ≤ ((n : ℝ) ^ 2 * L ^ 2) ^ 4 := by
    have e := bigL0_pow8 hn
    have hL8 : bigL0 1 n ^ 8 ≤ L ^ 8 := pow_le_pow_left₀ hL0 hreg.le 8
    have hn78 : (n : ℝ) ^ 7 ≤ (n : ℝ) ^ 8 := pow_le_pow_right₀ hn' (by norm_num)
    calc N ^ 2 = (n : ℝ) ^ 7 * bigL0 1 n ^ 8 := e.symm
      _ ≤ (n : ℝ) ^ 8 * L ^ 8 := mul_le_mul hn78 hL8 (by positivity) (by positivity)
      _ = ((n : ℝ) ^ 2 * L ^ 2) ^ 4 := by ring
  have hsq : Real.sqrt N ≤ (n : ℝ) ^ 2 * L ^ 2 := by
    rw [← pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)]
    calc Real.sqrt N ^ 4 = (Real.sqrt N ^ 2) ^ 2 := by ring
      _ = N ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      _ ≤ _ := h8
  have hsN : Real.sqrt N ≤ N := sqrt_le_self' hN1
  have hD : Real.sqrt N ≤ 2 ^ β := le_trans (le_min hsN hsq) hmin
  have hb0 : (0 : ℝ) ≤ 2 ^ τ := by positivity
  have hS0 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by positivity)
  have hbS : (2 : ℝ) ^ τ ≤ Real.sqrt N := by
    have : Real.sqrt N * 2 ^ τ ≤ Real.sqrt N * Real.sqrt N :=
      calc Real.sqrt N * 2 ^ τ ≤ 2 ^ β * 2 ^ τ := mul_le_mul_of_nonneg_right hD hb0
        _ = N := hDb
        _ = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt (by positivity)).symm
    exact le_of_mul_le_mul_left this hS0
  calc ((2 : ℝ) ^ τ) ^ 2 ≤ Real.sqrt N ^ 2 := pow_le_pow_left₀ hb0 hbS 2
    _ = N := Real.sq_sqrt (by positivity)

/-! ## The corrections' short times -/

/-- **The later corrections** (p. 25: "For `2 ≤ j ≤ J` with `G_{0,j} ≠ 0`, Eq. (E12) gives
`eα_j/2 ≤ Cn²N^{3−2j} < 1` and `log(2/(eα_j)) = Ω((j−1)n)`"; corrections are counted here from
`0`): for `j ≥ 1`, `θ = eα/2` has `0 < θ < 1` and `log(1/θ) ≥ jn/3`, once `120Kn² ≤ √N`. -/
lemma corr_theta {n : ℕ} (hn : 1 ≤ n) {L K α : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ 2 ^ n) (_hK : 0 ≤ K)
    (hbig : 120 * K * (n : ℝ) ^ 2 ≤ Real.sqrt (2 ^ n)) (hα0 : 0 < α) {j : ℕ} (hj : 1 ≤ j)
    (hα : α ≤ 80 * K * (n : ℝ) ^ 2 * L / (((2 : ℝ) ^ n) ^ 2) ^ j) :
    0 < Real.exp 1 * α * |(1 : ℝ)| / 2 ∧ Real.exp 1 * α * |(1 : ℝ)| / 2 < 1 ∧
      (j : ℝ) * n / 3 ≤ Real.log (1 / (Real.exp 1 * α * |(1 : ℝ)| / 2)) := by
  rw [abs_one, mul_one]
  set N : ℝ := (2 : ℝ) ^ n with hN
  set S := Real.sqrt N with hS
  have hN0 : 0 < N := by positivity
  have hS2 : S ^ 2 = N := Real.sq_sqrt hN0.le
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have h2N : (2 : ℝ) ≤ N :=
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hS1 : 1 < S := by nlinarith
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  set θ := Real.exp 1 * α / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  set m := 4 * j - 3 with hm
  have hm1 : 1 ≤ m := by omega
  have hSj : (N ^ 2) ^ j = S ^ m * S ^ 3 := by
    rw [← hS2, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hSm0 : 0 < S ^ m := pow_pos (by linarith) m
  -- `θ S^{4j} ≤ S³`
  have hkey : θ * S ^ m ≤ 1 := by
    have hpos : 0 < (N ^ 2) ^ j := by positivity
    have hαN : α * (N ^ 2) ^ j ≤ 80 * K * (n : ℝ) ^ 2 * L := by
      rwa [le_div_iff₀ hpos] at hα
    have h1 : θ * (N ^ 2) ^ j ≤ 120 * K * (n : ℝ) ^ 2 * L := by
      have hαN0 : 0 ≤ α * (N ^ 2) ^ j := by positivity
      have : θ * (N ^ 2) ^ j = Real.exp 1 / 2 * (α * (N ^ 2) ^ j) := by rw [hθ]; ring
      rw [this]
      have h3 : Real.exp 1 / 2 * (α * (N ^ 2) ^ j) ≤ 3 / 2 * (α * (N ^ 2) ^ j) :=
        mul_le_mul_of_nonneg_right (by linarith) hαN0
      nlinarith
    have h2 : 120 * K * (n : ℝ) ^ 2 * L ≤ S * N :=
      calc 120 * K * (n : ℝ) ^ 2 * L ≤ S * L := mul_le_mul_of_nonneg_right hbig hL0
        _ ≤ S * N := mul_le_mul_of_nonneg_left hL hS0
    have h3 : θ * S ^ m * S ^ 3 ≤ 1 * S ^ 3 := by
      calc θ * S ^ m * S ^ 3 = θ * (N ^ 2) ^ j := by rw [hSj]; ring
        _ ≤ S * N := h1.trans h2
        _ = 1 * S ^ 3 := by rw [← hS2]; ring
    exact le_of_mul_le_mul_right h3 (pow_pos (by linarith) 3)
  have hθle : θ ≤ 1 / S ^ m := by rw [le_div_iff₀ hSm0]; exact hkey
  have hSm1 : 1 < S ^ m := one_lt_pow₀ hS1 (by omega)
  refine ⟨hθ0, ?_, ?_⟩
  · calc θ ≤ 1 / S ^ m := hθle
      _ < 1 := by rw [div_lt_one hSm0]; exact hSm1
  · have hinv : S ^ m ≤ 1 / θ := by rw [le_div_iff₀ hθ0]; linarith
    have hlog : Real.log (S ^ m) ≤ Real.log (1 / θ) := Real.log_le_log hSm0 hinv
    have hlogS : Real.log S = n * Real.log 2 / 2 := by
      rw [hS, Real.log_sqrt hN0.le, hN, Real.log_pow]
    have hm' : (m : ℝ) = 4 * j - 3 := by
      rw [hm]
      have : 3 ≤ 4 * j := by omega
      push_cast [Nat.cast_sub this]
      ring
    rw [Real.log_pow, hlogS, hm'] at hlog
    have hl2 := Real.log_two_gt_d9
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h4 : (j : ℝ) * n / 3 ≤ (4 * j - 3) * (n * Real.log 2 / 2) := by
      have : (j : ℝ) ≤ 4 * j - 3 := by linarith
      have h5 : (j : ℝ) * n / 3 ≤ j * (n * Real.log 2 / 2) := by
        have : (n : ℝ) / 3 ≤ n * Real.log 2 / 2 := by nlinarith
        nlinarith
      have h6 : (j : ℝ) * (n * Real.log 2 / 2) ≤ (4 * j - 3) * (n * Real.log 2 / 2) :=
        mul_le_mul_of_nonneg_right this (by positivity)
      linarith
    linarith

/-- The harmonic sum over the later corrections (p. 25, "totaling `O(1 + (L/n) log L)`"). -/
lemma harmonic_le_three_n {k n : ℕ} (hn : 1 ≤ n) (hk : (k : ℝ) ≤ 2 * 2 ^ n) :
    ∑ i ∈ range k, ((i : ℝ) + 1)⁻¹ ≤ 3 * n := by
  have h := harmonic_le_one_add_log k
  have e : ((harmonic k : ℚ) : ℝ) = ∑ i ∈ range k, ((i : ℝ) + 1)⁻¹ := by
    simp [harmonic]
  rw [← e]
  refine h.trans ?_
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
    linarith
  · have hk1 : (0 : ℝ) < k := by exact_mod_cast hk0
    have h1 : Real.log k ≤ Real.log (2 * 2 ^ n) := Real.log_le_log hk1 hk
    have e2 : Real.log (2 * 2 ^ n) = ((n : ℝ) + 1) * Real.log 2 := by
      rw [← pow_succ', Real.log_pow]
      push_cast
      ring
    have h2 := log_two_lt_seven_tenths
    have h3 := log_two_pos'
    rw [e2] at h1
    nlinarith

/-! ## Logarithms of the precisions -/

lemma logb_inv_eps_ge {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) : 1 ≤ Real.logb 2 (1 / ε) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one, le_div_iff₀ hε]
  linarith

lemma log_inv_eps_le {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    Real.log (1 / ε) ≤ Real.logb 2 (1 / ε) := by
  have h1 := logb_inv_eps_ge hε hε2
  have e : Real.log (1 / ε) = Real.logb 2 (1 / ε) * Real.log 2 := by
    rw [Real.logb, div_mul_cancel₀ _ log_two_pos'.ne']
  rw [e]
  have := log_two_lt_seven_tenths
  have := log_two_pos'
  nlinarith

/-- **`log(1/δ) = O(L)`** (p. 24: "The bounds … make `N_sim` polynomial in `N`, so
`log(1/δ) = O(L)`"): `δ = ε/(8(M + 1))` with `M + 1 ≤ KN⁴`. -/
lemma log_delta_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {M K : ℝ}
    (hK : 1 ≤ K) (hM : 0 ≤ M) (hMK : M + 1 ≤ K * ((2 : ℝ) ^ n) ^ 4) :
    Real.log (1 / (ε / (8 * (M + 1)))) ≤ (7 + Real.log K) * bigL n ε := by
  have e : 1 / (ε / (8 * (M + 1))) = 8 * (M + 1) * (1 / ε) := by field_simp
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
  have h1 : Real.log (M + 1) ≤ Real.log K + 4 * n * Real.log 2 :=
    calc Real.log (M + 1) ≤ Real.log (K * ((2 : ℝ) ^ n) ^ 4) :=
          Real.log_le_log (by linarith) hMK
      _ = Real.log K + 4 * n * Real.log 2 := by
          rw [Real.log_mul (by positivity) (by positivity), ← pow_mul, Real.log_pow]
          push_cast
          ring
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h2 := log_inv_eps_le hε hε2
  have h3 := logb_inv_eps_ge hε hε2
  have hl2 := log_two_lt_seven_tenths
  have hl0 := log_two_pos'
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold bigL
  set ℓ := Real.logb 2 (1 / ε)
  have a1 : (n : ℝ) * Real.log 2 ≤ n * 0.7 := mul_le_mul_of_nonneg_left hl2.le (by positivity)
  have a2 : Real.log K ≤ Real.log K * ((n : ℝ) + ℓ) := by
    have : (1 : ℝ) ≤ n + ℓ := by linarith
    nlinarith
  nlinarith

/-- **Each rotation costs `O(L)`** (p. 24: "The query bounds in Lemma 3 make `N_rot` polynomial in
`N`, so each rotation costs `O(L)` by Eq. (3)"): `η = ε/(8(M + 1))` with `M + 1 ≤ KN⁴`. -/
lemma logb_eta_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {M K : ℝ}
    (hK : 1 ≤ K) (hM : 0 ≤ M) (hMK : M + 1 ≤ K * ((2 : ℝ) ^ n) ^ 4) :
    Real.logb 2 (2 / (ε / (8 * (M + 1)))) ≤ (8 + Real.logb 2 K) * bigL n ε := by
  have e : 2 / (ε / (8 * (M + 1))) = 2 ^ 4 * (M + 1) * (1 / ε) := by field_simp; ring
  rw [e, Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity)]
  have h16 : Real.logb 2 ((2 : ℝ) ^ 4) = 4 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have h1 : Real.logb 2 (M + 1) ≤ Real.logb 2 K + 4 * n :=
    calc Real.logb 2 (M + 1) ≤ Real.logb 2 (K * ((2 : ℝ) ^ n) ^ 4) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) hMK
      _ = Real.logb 2 K + 4 * n := by
          rw [Real.logb_mul (by positivity) (by positivity), ← pow_mul, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          push_cast
          ring
  have h3 := logb_inv_eps_ge hε hε2
  have hlogK : 0 ≤ Real.logb 2 K := Real.logb_nonneg (by norm_num) hK
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold bigL
  set ℓ := Real.logb 2 (1 / ε)
  have a2 : Real.logb 2 K ≤ Real.logb 2 K * ((n : ℝ) + ℓ) := by
    have : (1 : ℝ) ≤ n + ℓ := by linarith
    nlinarith
  rw [h16]
  nlinarith

/-- **The catalyst** (p. 25: "catalyst preparation and unpreparation `O(nL)`"):
`B log(B/δ_c) ≤ 260nL` for `δ_c = ε/16` and `B ≤ 4n`. -/
lemma catalyst_log_le {n B : ℕ} (hn : 1 ≤ n) (hB2 : 2 ≤ B) (hB : B ≤ 4 * n) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    (B : ℝ) * Real.log (B / (ε / 16)) ≤ 260 * n * bigL n ε := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have e : (B : ℝ) / (ε / 16) = 16 * B * (1 / ε) := by field_simp
  rw [e, Real.log_mul (by positivity) (by positivity)]
  have h1 : Real.log (16 * B) ≤ 16 * B :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h2 := log_inv_eps_le hε hε2
  have h3 := logb_inv_eps_ge hε hε2
  have hB' : (B : ℝ) ≤ 4 * n := by exact_mod_cast hB
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold bigL
  set ℓ := Real.logb 2 (1 / ε)
  have a1 : (B : ℝ) * Real.log (16 * B) ≤ B * (16 * B) := mul_le_mul_of_nonneg_left h1 hB0.le
  have a2 : (B : ℝ) * Real.log (1 / ε) ≤ B * ℓ := mul_le_mul_of_nonneg_left h2 hB0.le
  have a3 : (B : ℝ) * (16 * B) ≤ 4 * n * (16 * (4 * n)) := by nlinarith
  have a4 : (B : ℝ) * ℓ ≤ 4 * n * ℓ := mul_le_mul_of_nonneg_right hB' (by linarith)
  nlinarith

/-- **The accumulated phase** (p. 25, "the accumulated phase `O(L)`"): `log₂(2/(ε/8)) ≤ 5L`. -/
lemma phase_log_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    Real.logb 2 (2 / (ε / 8)) ≤ 5 * bigL n ε := by
  have e : 2 / (ε / 8) = 2 ^ 4 * (1 / ε) := by field_simp; ring
  rw [e, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  have h3 := logb_inv_eps_ge hε hε2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold bigL
  push_cast
  linarith

/-! ## The levels (E13) -/

/-- **A level's queries** (p. 24: "`Q_l = O(∑_k α_k^{(l)} + N_q^{(l)}L) = O(a_l√D n)`"). -/
lemma level_q {n β s : ℕ} (hn : 1 ≤ n) {L c C3' cA Kδ ℓδ al q : ℝ}
    (hL : (n : ℝ) ≤ L) (hc : 0 ≤ c) (hC3 : 0 ≤ C3') (hcA : 0 ≤ cA) (hKδ : 0 ≤ Kδ)
    (hal : 0 ≤ al) (hℓδ : ℓδ ≤ Kδ * L) (hs : (s : ℝ) * (n * L) ≤ Real.sqrt (2 ^ β) * al)
    (hq : q ≤ C3' * (36 * cA * al * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ n) +
      c * s * ((n : ℝ) + 1) ^ 2 * ℓδ)) :
    q ≤ C3' * (144 * cA + 4 * c * Kδ) * n * Real.sqrt (2 ^ β) * al := by
  set SD := Real.sqrt ((2 : ℝ) ^ β) with hSD
  have hSD0 : 0 ≤ SD := Real.sqrt_nonneg _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 < L := by linarith
  have hlog : Real.log (8 * 2 ^ n) ≤ 4 * n := by have := log_eight_le n; linarith
  have h1 : 36 * cA * al * SD * Real.log (8 * 2 ^ n) ≤ 144 * cA * n * SD * al := by
    have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 36 * cA * al * SD by positivity)
    linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h2 : c * s * ((n : ℝ) + 1) ^ 2 * ℓδ ≤ c * s * ((n : ℝ) + 1) ^ 2 * (Kδ * L) :=
    mul_le_mul_of_nonneg_left hℓδ (by positivity)
  have h3 : c * s * ((n : ℝ) + 1) ^ 2 * (Kδ * L) * n ≤ 4 * c * Kδ * n * SD * al * n := by
    have e : c * s * ((n : ℝ) + 1) ^ 2 * (Kδ * L) * n =
        c * Kδ * ((n : ℝ) + 1) ^ 2 * (s * (n * L)) := by ring
    rw [e]
    have hn2 : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    calc c * Kδ * ((n : ℝ) + 1) ^ 2 * (s * (n * L)) ≤ c * Kδ * ((n : ℝ) + 1) ^ 2 * (SD * al) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ c * Kδ * (4 * (n : ℝ) ^ 2) * (SD * al) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hn2 (by positivity)
      _ = 4 * c * Kδ * n * SD * al * n := by ring
  have h3' : c * s * ((n : ℝ) + 1) ^ 2 * (Kδ * L) ≤ 4 * c * Kδ * n * SD * al :=
    le_of_mul_le_mul_right h3 (by positivity)
  calc q ≤ C3' * (36 * cA * al * SD * Real.log (8 * 2 ^ n) + c * s * ((n : ℝ) + 1) ^ 2 * ℓδ) :=
        hq
    _ ≤ C3' * (144 * cA * n * SD * al + 4 * c * Kδ * n * SD * al) := by
        apply mul_le_mul_of_nonneg_left _ hC3
        linarith
    _ = C3' * (144 * cA + 4 * c * Kδ) * n * SD * al := by ring

/-- **(E13), first term** (p. 24: "Since `s_l ≥ 1` implies `s_l ≥ c_s√D a_l/(2nL)`, the per-query
cost `O(N√(B/s_l) + b²B)` with `B = O(n)` gives the level cost `O(n²ND^{1/4}√(a_lL) + …)`"). -/
lemma level_main {n β s : ℕ} (hn : 1 ≤ n) {L c C3' cA Kδ ℓδ al q B : ℝ}
    (hL : (n : ℝ) ≤ L) (hB0 : 0 ≤ B) (hB : B ≤ 4 * n) (hc : 0 ≤ c) (hC3 : 0 ≤ C3')
    (hcA : 0 ≤ cA) (hKδ : 0 ≤ Kδ) (hal : 0 ≤ al) (hℓδ : ℓδ ≤ Kδ * L) (hs1 : 1 ≤ s)
    (hsu : (s : ℝ) * (n * L) ≤ Real.sqrt (2 ^ β) * al)
    (hsl : Real.sqrt (2 ^ β) * al ≤ 2 * (n * L) * s)
    (hq : q ≤ C3' * (36 * cA * al * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ n) +
      c * s * ((n : ℝ) + 1) ^ 2 * ℓδ)) :
    c * ((2 : ℝ) ^ n * Real.sqrt (B / s)) * q ≤
      c * C3' * (432 * cA + 8 * c * Kδ) * (n : ℝ) ^ 2 * 2 ^ n * Real.sqrt al *
        Real.sqrt (Real.sqrt (2 ^ β) * L) := by
  set SD := Real.sqrt ((2 : ℝ) ^ β) with hSD
  set N : ℝ := (2 : ℝ) ^ n with hN
  set S := Real.sqrt (s : ℝ) with hS
  set t := Real.sqrt (n : ℝ) with ht
  set r := Real.sqrt al with hr
  set R := Real.sqrt (SD * L) with hR
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hL0 : 0 < L := by linarith
  have hSD0 : 0 ≤ SD := Real.sqrt_nonneg _
  have hN0 : 0 < N := by positivity
  have hS0 : 0 < S := Real.sqrt_pos.2 (by linarith)
  have hS2 : S ^ 2 = s := Real.sq_sqrt (by linarith)
  have ht2 : t ^ 2 = n := Real.sq_sqrt (by linarith)
  have hr2 : r ^ 2 = al := Real.sq_sqrt hal
  have hR2 : R ^ 2 = SD * L := Real.sq_sqrt (by positivity)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hBs : Real.sqrt (B / s) = Real.sqrt B / S := Real.sqrt_div hB0 _
  have hBt : Real.sqrt B ≤ 2 * t := by
    have h4 : Real.sqrt (4 * n) = 2 * t := by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [← h4]
    exact Real.sqrt_le_sqrt hB
  -- `a_l√D ≤ √2·√a_l·√n·√(√D L)·√s` (from `s ≥ √D a_l/(2nL)`)
  have hk1 : al * SD ≤ Real.sqrt 2 * (r * t * R * S) := by
    have hl : 0 ≤ al * SD := by positivity
    have hrhs : 0 ≤ Real.sqrt 2 * (r * t * R * S) := by positivity
    rw [← pow_le_pow_iff_left₀ hl hrhs (by norm_num : (2 : ℕ) ≠ 0)]
    have e : (Real.sqrt 2 * (r * t * R * S)) ^ 2 = 2 * (al * n * (SD * L) * s) := by
      rw [show (Real.sqrt 2 * (r * t * R * S)) ^ 2 =
          Real.sqrt 2 ^ 2 * (r ^ 2 * t ^ 2 * R ^ 2 * S ^ 2) by ring,
        Real.sq_sqrt (by norm_num), hr2, ht2, hR2, hS2]
    rw [e]
    calc (al * SD) ^ 2 = (al * SD) * (SD * al) := by ring
      _ ≤ (al * SD) * (2 * (n * L) * s) := mul_le_mul_of_nonneg_left hsl hl
      _ = 2 * (al * n * (SD * L) * s) := by ring
  -- `nL√s ≤ √a_l·√n·√(√D L)` (from `s ≤ √D a_l/(nL)`)
  have hk2 : n * L * S ≤ r * t * R := by
    have hl : 0 ≤ n * L * S := by positivity
    rw [← pow_le_pow_iff_left₀ hl (by positivity) (by norm_num : (2 : ℕ) ≠ 0)]
    have e1 : (n * L * S) ^ 2 = (s * (n * L)) * (n * L) := by rw [mul_pow, hS2]; ring
    have e2 : (r * t * R) ^ 2 = (SD * al) * (n * L) := by
      rw [mul_pow, mul_pow, hr2, ht2, hR2]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hsu (by positivity)
  have hlog : Real.log (8 * N) ≤ 4 * n := by have := log_eight_le n; linarith
  have hlog0 : 0 ≤ Real.log (8 * N) := (log_eight_pos n).le
  have hA : 36 * cA * al * SD * Real.log (8 * N) ≤
      36 * cA * (4 * n) * (Real.sqrt 2 * (r * t * R)) * S :=
    calc 36 * cA * al * SD * Real.log (8 * N) = 36 * cA * Real.log (8 * N) * (al * SD) := by ring
      _ ≤ 36 * cA * Real.log (8 * N) * (Real.sqrt 2 * (r * t * R * S)) :=
          mul_le_mul_of_nonneg_left hk1 (by positivity)
      _ ≤ 36 * cA * (4 * n) * (Real.sqrt 2 * (r * t * R * S)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 36 * cA * (4 * n) * (Real.sqrt 2 * (r * t * R)) * S := by ring
  have hM : c * s * ((n : ℝ) + 1) ^ 2 * ℓδ ≤ 4 * c * Kδ * n * (r * t * R) * S := by
    have hn2 : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    have hs0 : (0 : ℝ) ≤ s := by linarith
    calc c * s * ((n : ℝ) + 1) ^ 2 * ℓδ ≤ c * s * ((n : ℝ) + 1) ^ 2 * (Kδ * L) :=
          mul_le_mul_of_nonneg_left hℓδ (by positivity)
      _ ≤ c * s * (4 * (n : ℝ) ^ 2) * (Kδ * L) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hn2 (by positivity)
      _ = 4 * c * Kδ * n * (n * L * S) * S := by rw [← hS2]; ring
      _ ≤ 4 * c * Kδ * n * (r * t * R) * S := by
          apply mul_le_mul_of_nonneg_right _ hS0.le
          exact mul_le_mul_of_nonneg_left hk2 (by positivity)
  have hq' : q ≤ C3' * ((36 * cA * (4 * n) * Real.sqrt 2 + 4 * c * Kδ * n) * (r * t * R) * S) :=
    calc q ≤ C3' * (36 * cA * al * SD * Real.log (8 * N) + c * s * ((n : ℝ) + 1) ^ 2 * ℓδ) := hq
      _ ≤ C3' * (36 * cA * (4 * n) * (Real.sqrt 2 * (r * t * R)) * S +
          4 * c * Kδ * n * (r * t * R) * S) := by
          apply mul_le_mul_of_nonneg_left _ hC3
          linarith
      _ = C3' * ((36 * cA * (4 * n) * Real.sqrt 2 + 4 * c * Kδ * n) * (r * t * R) * S) := by ring
  rw [hBs]
  have hcN : 0 ≤ c * (N * (Real.sqrt B / S)) := by positivity
  have hK0 : 0 ≤ 36 * cA * (4 * n) * Real.sqrt 2 + 4 * c * Kδ * n := by positivity
  have h2 := sqrt_two_le
  calc c * (N * (Real.sqrt B / S)) * q ≤ c * (N * (Real.sqrt B / S)) *
        (C3' * ((36 * cA * (4 * n) * Real.sqrt 2 + 4 * c * Kδ * n) * (r * t * R) * S)) :=
        mul_le_mul_of_nonneg_left hq' hcN
    _ = c * N * Real.sqrt B * C3' * (36 * cA * (4 * n) * Real.sqrt 2 + 4 * c * Kδ * n) *
          (r * t * R) * (S / S) := by ring
    _ = c * N * Real.sqrt B * C3' * (36 * cA * (4 * n) * Real.sqrt 2 + 4 * c * Kδ * n) *
          (r * t * R) := by rw [div_self hS0.ne', mul_one]
    _ ≤ c * N * (2 * t) * C3' * (36 * cA * (4 * n) * Real.sqrt 2 + 4 * c * Kδ * n) *
          (r * t * R) := by gcongr
    _ = c * C3' * (2 * (144 * Real.sqrt 2 * cA + 4 * c * Kδ)) * n * t ^ 2 * N * r * R := by ring
    _ ≤ c * C3' * (432 * cA + 8 * c * Kδ) * n * t ^ 2 * N * r * R := by
        have : 2 * (144 * Real.sqrt 2 * cA + 4 * c * Kδ) ≤ 432 * cA + 8 * c * Kδ := by nlinarith
        gcongr
    _ = c * C3' * (432 * cA + 8 * c * Kδ) * (n : ℝ) ^ 2 * N * r * R := by rw [ht2]; ring

/-- **(E13)** (p. 24) for one level, with the changes of basis (`2c√N`) and the rotations and
reflections of App. E3 "Remaining resources" (p. 25). -/
lemma level_T {n β τ s a : ℕ} (hn : 1 ≤ n) {L c C3' cA Kδ Kl K₁ ℓδ lam al q T B : ℝ}
    (hL : (n : ℝ) ≤ L) (hB0 : 0 ≤ B) (hB : B ≤ 4 * n) (hc : 0 ≤ c) (hC3 : 0 ≤ C3')
    (hcA : 0 ≤ cA) (hKδ : 0 ≤ Kδ) (hKl : 0 ≤ Kl) (hK₁ : 0 ≤ K₁) (hal : 0 ≤ al)
    (hℓδ : ℓδ ≤ Kδ * L) (_hlam0 : 0 ≤ lam) (hlam : lam ≤ Kl * L) (ha : (a : ℝ) + 1 ≤ n + 5)
    (hs1 : 1 ≤ s) (hsu : (s : ℝ) * (n * L) ≤ Real.sqrt (2 ^ β) * al)
    (hsl : Real.sqrt (2 ^ β) * al ≤ 2 * (n * L) * s) (hq0 : 0 ≤ q)
    (hq : q ≤ C3' * (36 * cA * al * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ n) +
      c * s * ((n : ℝ) + 1) ^ 2 * ℓδ))
    (hT : T ≤ 2 * (c * Real.sqrt (2 ^ n)) +
      (c * ((2 : ℝ) ^ n * Real.sqrt (B / s) + ((2 : ℝ) ^ τ) ^ 2 * B) + K₁ * ((a : ℝ) + 1) +
        K₁ * lam) * q) :
    T ≤ 2 * (c * Real.sqrt (2 ^ n)) +
      c * C3' * (432 * cA + 8 * c * Kδ) * (n : ℝ) ^ 2 * 2 ^ n * Real.sqrt al *
        Real.sqrt (Real.sqrt (2 ^ β) * L) +
      4 * c * (C3' * (144 * cA + 4 * c * Kδ)) * (n : ℝ) ^ 2 * Real.sqrt (2 ^ β) *
        ((2 : ℝ) ^ τ) ^ 2 * al +
      K₁ * (6 + Kl) * (C3' * (144 * cA + 4 * c * Kδ)) * n * Real.sqrt (2 ^ β) * L * al := by
  set Kq := C3' * (144 * cA + 4 * c * Kδ) with hKq
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 ≤ L := by linarith
  have hqK : q ≤ Kq * n * Real.sqrt (2 ^ β) * al :=
    level_q hn hL hc hC3 hcA hKδ hal hℓδ hsu hq
  have hmain := level_main hn hL hB0 hB hc hC3 hcA hKδ hal hℓδ hs1 hsu hsl hq
  have hSD0 : 0 ≤ Real.sqrt ((2 : ℝ) ^ β) := Real.sqrt_nonneg _
  have hb0 : (0 : ℝ) ≤ ((2 : ℝ) ^ τ) ^ 2 := by positivity
  have h2 : c * (((2 : ℝ) ^ τ) ^ 2 * B) * q ≤
      4 * c * Kq * (n : ℝ) ^ 2 * Real.sqrt (2 ^ β) * ((2 : ℝ) ^ τ) ^ 2 * al :=
    calc c * (((2 : ℝ) ^ τ) ^ 2 * B) * q ≤ c * (((2 : ℝ) ^ τ) ^ 2 * (4 * n)) *
          (Kq * n * Real.sqrt (2 ^ β) * al) := by gcongr
      _ = 4 * c * Kq * (n : ℝ) ^ 2 * Real.sqrt (2 ^ β) * ((2 : ℝ) ^ τ) ^ 2 * al := by ring
  have h3 : (K₁ * ((a : ℝ) + 1) + K₁ * lam) * q ≤
      K₁ * (6 + Kl) * Kq * n * Real.sqrt (2 ^ β) * L * al := by
    have ha' : (a : ℝ) + 1 + lam ≤ (6 + Kl) * L := by nlinarith
    have hKq0 : 0 ≤ Kq * n * Real.sqrt (2 ^ β) * al := le_trans hq0 hqK
    calc (K₁ * ((a : ℝ) + 1) + K₁ * lam) * q = K₁ * ((a : ℝ) + 1 + lam) * q := by ring
      _ ≤ K₁ * ((6 + Kl) * L) * (Kq * n * Real.sqrt (2 ^ β) * al) := by gcongr
      _ = K₁ * (6 + Kl) * Kq * n * Real.sqrt (2 ^ β) * L * al := by ring
  have e : (c * ((2 : ℝ) ^ n * Real.sqrt (B / s) + ((2 : ℝ) ^ τ) ^ 2 * B) + K₁ * ((a : ℝ) + 1) +
      K₁ * lam) * q = c * ((2 : ℝ) ^ n * Real.sqrt (B / s)) * q +
        c * (((2 : ℝ) ^ τ) ^ 2 * B) * q + (K₁ * ((a : ℝ) + 1) + K₁ * lam) * q := by ring
  rw [e] at hT
  linarith

/-- **The levels** (p. 25: "Summing over `0 ≤ l < l_*`, with `∑_l √a_l, ∑_l a_l = O(1)`, gives
`O(n²(ND^{1/4}√L + √D b²))`"), with the changes of basis and the rotations and reflections. -/
lemma levels_T {n β τ k : ℕ} (hn : 1 ≤ n) {L c C3' cA Kδ Kl K₁ ℓδ lam B : ℝ}
    (hL : (n : ℝ) ≤ L) (hB0 : 0 ≤ B) (hB : B ≤ 4 * n) (hc : 0 ≤ c) (hC3 : 0 ≤ C3')
    (hcA : 0 ≤ cA) (hKδ : 0 ≤ Kδ) (hKl : 0 ≤ Kl) (hK₁ : 0 ≤ K₁) (hℓδ : ℓδ ≤ Kδ * L)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ Kl * L) (T q : ℕ → ℝ) (s a : ℕ → ℕ)
    (h : ∀ l, l < k → 1 ≤ s l ∧ ((a l : ℝ) + 1 ≤ n + 5) ∧
      (s l : ℝ) * (n * L) ≤ Real.sqrt (2 ^ β) * aL l ∧
      Real.sqrt (2 ^ β) * aL l ≤ 2 * (n * L) * s l ∧ 0 ≤ q l ∧
      q l ≤ C3' * (36 * cA * aL l * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ n) +
        c * s l * ((n : ℝ) + 1) ^ 2 * ℓδ) ∧
      T l ≤ 2 * (c * Real.sqrt (2 ^ n)) +
        (c * ((2 : ℝ) ^ n * Real.sqrt (B / s l) + ((2 : ℝ) ^ τ) ^ 2 * B) + K₁ * ((a l : ℝ) + 1) +
          K₁ * lam) * q l) :
    ∑ l ∈ range k, T l ≤ k * (2 * (c * Real.sqrt (2 ^ n))) +
        7 * (c * C3' * (432 * cA + 8 * c * Kδ)) * (n : ℝ) ^ 2 *
          ((2 : ℝ) ^ n * Real.sqrt (Real.sqrt (2 ^ β) * L)) +
        9 * (4 * c * (C3' * (144 * cA + 4 * c * Kδ))) * (n : ℝ) ^ 2 *
          (Real.sqrt (2 ^ β) * ((2 : ℝ) ^ τ) ^ 2) +
        9 * (K₁ * (6 + Kl) * (C3' * (144 * cA + 4 * c * Kδ))) * n * Real.sqrt (2 ^ β) * L ∧
      ∑ l ∈ range k, q l ≤ 9 * (C3' * (144 * cA + 4 * c * Kδ)) * n * Real.sqrt (2 ^ β) := by
  set Ka := c * C3' * (432 * cA + 8 * c * Kδ) with hKa
  set Kq := C3' * (144 * cA + 4 * c * Kδ) with hKq
  set X := (2 : ℝ) ^ n * Real.sqrt (Real.sqrt (2 ^ β) * L) with hX
  set Y := Real.sqrt (2 ^ β) * ((2 : ℝ) ^ τ) ^ 2 with hY
  have hKa0 : 0 ≤ Ka := by positivity
  have hKq0 : 0 ≤ Kq := by positivity
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hL0 : 0 ≤ L := le_trans (Nat.cast_nonneg n) hL
  have hSD0 : 0 ≤ Real.sqrt ((2 : ℝ) ^ β) := Real.sqrt_nonneg _
  have hper : ∀ l, l < k → T l ≤ 2 * (c * Real.sqrt (2 ^ n)) +
      Ka * (n : ℝ) ^ 2 * X * Real.sqrt (aL l) + 4 * c * Kq * (n : ℝ) ^ 2 * Y * aL l +
      K₁ * (6 + Kl) * Kq * n * Real.sqrt (2 ^ β) * L * aL l := by
    intro l hl
    obtain ⟨hs1, ha, hsu, hsl, hq0, hq, hT⟩ := h l hl
    have := level_T hn hL hB0 hB hc hC3 hcA hKδ hKl hK₁ (aL_nonneg l) hℓδ hlam0 hlam ha hs1 hsu
      hsl hq0 hq hT
    have e1 : c * C3' * (432 * cA + 8 * c * Kδ) * (n : ℝ) ^ 2 * 2 ^ n * Real.sqrt (aL l) *
        Real.sqrt (Real.sqrt (2 ^ β) * L) = Ka * (n : ℝ) ^ 2 * X * Real.sqrt (aL l) := by
      rw [hKa, hX]; ring
    have e2 : 4 * c * (C3' * (144 * cA + 4 * c * Kδ)) * (n : ℝ) ^ 2 * Real.sqrt (2 ^ β) *
        ((2 : ℝ) ^ τ) ^ 2 * aL l = 4 * c * Kq * (n : ℝ) ^ 2 * Y * aL l := by
      rw [hKq, hY]; ring
    linarith
  have hperq : ∀ l, l < k → q l ≤ Kq * n * Real.sqrt (2 ^ β) * aL l := by
    intro l hl
    obtain ⟨hs1, ha, hsu, hsl, hq0, hq, hT⟩ := h l hl
    exact level_q hn hL hc hC3 hcA hKδ (aL_nonneg l) hℓδ hsu hq
  have hsq := sum_sqrt_aL_le k
  have hsa := sum_aL_le k
  constructor
  · calc ∑ l ∈ range k, T l ≤ ∑ l ∈ range k, (2 * (c * Real.sqrt (2 ^ n)) +
          Ka * (n : ℝ) ^ 2 * X * Real.sqrt (aL l) + 4 * c * Kq * (n : ℝ) ^ 2 * Y * aL l +
          K₁ * (6 + Kl) * Kq * n * Real.sqrt (2 ^ β) * L * aL l) :=
          sum_le_sum fun l hl => hper l (mem_range.1 hl)
      _ = k * (2 * (c * Real.sqrt (2 ^ n))) +
          Ka * (n : ℝ) ^ 2 * X * ∑ l ∈ range k, Real.sqrt (aL l) +
          4 * c * Kq * (n : ℝ) ^ 2 * Y * ∑ l ∈ range k, aL l +
          K₁ * (6 + Kl) * Kq * n * Real.sqrt (2 ^ β) * L * ∑ l ∈ range k, aL l := by
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_range,
            nsmul_eq_mul, mul_sum, mul_sum, mul_sum]
      _ ≤ k * (2 * (c * Real.sqrt (2 ^ n))) + Ka * (n : ℝ) ^ 2 * X * 7 +
          4 * c * Kq * (n : ℝ) ^ 2 * Y * 9 + K₁ * (6 + Kl) * Kq * n * Real.sqrt (2 ^ β) * L * 9 := by
          gcongr
      _ = _ := by ring
  · calc ∑ l ∈ range k, q l ≤ ∑ l ∈ range k, Kq * n * Real.sqrt (2 ^ β) * aL l :=
          sum_le_sum fun l hl => hperq l (mem_range.1 hl)
      _ = Kq * n * Real.sqrt (2 ^ β) * ∑ l ∈ range k, aL l := by rw [mul_sum]
      _ ≤ Kq * n * Real.sqrt (2 ^ β) * 9 := by gcongr
      _ = 9 * Kq * n * Real.sqrt (2 ^ β) := by ring

/-! ## The corrections -/

/-- **The corrections' queries** (p. 25: "Simulating `e^{iG̃₁}` requires `O(α₁ + L) = O(n²L)`
queries … The short-time simulation bound in Lemma 3 therefore gives `O(1 + L/((j−1)n))` queries
…, totaling `O(1 + (L/n) log L)` over `2 ≤ j ≤ J`"): `k + 1` corrections take at most
`C₃'(80C_A + 10K_δ + 2)n²L` queries. -/
lemma corr_queries {n k : ℕ} (hn : 1 ≤ n) {L C3' cA Kδ ℓδ : ℝ} (q : ℕ → ℝ)
    (hL : (n : ℝ) ≤ L) (hLN : L ≤ 2 ^ n) (hC3 : 0 ≤ C3') (_hcA : 0 ≤ cA) (hKδ : 0 ≤ Kδ)
    (hℓδ0 : 0 ≤ ℓδ) (hℓδ : ℓδ ≤ Kδ * L) (hk : (k : ℝ) ≤ 2 * L)
    (hq0 : q 0 ≤ C3' * (80 * cA * (n : ℝ) ^ 2 * L + ℓδ))
    (hqj : ∀ j, j < k → q (j + 1) ≤ C3' * (1 + 3 * ℓδ / n * ((j : ℝ) + 1)⁻¹)) :
    ∑ j ∈ range (k + 1), q j ≤ C3' * (80 * cA + 10 * Kδ + 2) * (n : ℝ) ^ 2 * L := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL1 : 1 ≤ L := le_trans hn' hL
  have hH : ∑ i ∈ range k, ((i : ℝ) + 1)⁻¹ ≤ 3 * n :=
    harmonic_le_three_n hn (by linarith)
  have hsum : ∑ j ∈ range k, q (j + 1) ≤ C3' * (k + 3 * ℓδ / n * (3 * n)) :=
    calc ∑ j ∈ range k, q (j + 1) ≤ ∑ j ∈ range k, C3' * (1 + 3 * ℓδ / n * ((j : ℝ) + 1)⁻¹) :=
          sum_le_sum fun j hj => hqj j (mem_range.1 hj)
      _ = C3' * (k + 3 * ℓδ / n * ∑ j ∈ range k, ((j : ℝ) + 1)⁻¹) := by
          rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← mul_sum]
      _ ≤ C3' * (k + 3 * ℓδ / n * (3 * n)) := by gcongr
  have e : 3 * ℓδ / n * (3 * n) = 9 * ℓδ := by field_simp; ring
  rw [e] at hsum
  rw [sum_range_succ']
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn'
  have hL2 : L ≤ (n : ℝ) ^ 2 * L := le_mul_of_one_le_left (by linarith) hn2
  have h1 : C3' * (k + 9 * ℓδ) ≤ C3' * ((2 + 9 * Kδ) * ((n : ℝ) ^ 2 * L)) := by
    apply mul_le_mul_of_nonneg_left _ hC3
    have : (2 + 9 * Kδ) * L ≤ (2 + 9 * Kδ) * ((n : ℝ) ^ 2 * L) :=
      mul_le_mul_of_nonneg_left hL2 (by positivity)
    linarith
  have h2 : C3' * (80 * cA * (n : ℝ) ^ 2 * L + ℓδ) ≤
      C3' * ((80 * cA + Kδ) * ((n : ℝ) ^ 2 * L)) := by
    apply mul_le_mul_of_nonneg_left _ hC3
    have : Kδ * L ≤ Kδ * ((n : ℝ) ^ 2 * L) := mul_le_mul_of_nonneg_left hL2 hKδ
    linarith
  linarith

/-- **The corrections' cost** (p. 25: "At `O(N√B + b²B)` per query, all corrections cost
`O(n^{5/2}NL + n³b²L)`", with `b² = O(N)` in both regimes, and the changes of basis, rotations and
reflections). -/
lemma corr_T {n β k : ℕ} (hn : 1 ≤ n) (hβ : β ≤ n) {L c K₁ Kl KC lam B b2 : ℝ}
    (hL : (n : ℝ) ≤ L) (hLN : L ≤ 2 ^ n) (hB0 : 0 ≤ B) (hB : B ≤ 4 * n) (hc : 0 ≤ c)
    (hK₁ : 0 ≤ K₁) (hKl : 0 ≤ Kl) (hKC : 0 ≤ KC) (hlam0 : 0 ≤ lam) (hlam : lam ≤ Kl * L)
    (hb2 : b2 ≤ 4 * 2 ^ n) (hb20 : 0 ≤ b2) (hk : (k : ℝ) + 1 ≤ 4 * L) (T q : ℕ → ℝ)
    (hq0 : ∀ j, 0 ≤ q j) (hqs : ∑ j ∈ range (k + 1), q j ≤ KC * (n : ℝ) ^ 2 * L)
    (hT : ∀ j, j < k + 1 → T j ≤ 2 * (c * Real.sqrt (2 ^ n)) +
      (c * ((2 : ℝ) ^ n * Real.sqrt B + b2 * B) + K₁ * (((β + 1 + 1 : ℕ) : ℝ) + 1) +
        K₁ * lam) * q j) :
    ∑ j ∈ range (k + 1), T j ≤ (8 * c + 18 * c * KC + K₁ * (4 + Kl) * KC) *
      ((n : ℝ) ^ 3 * (2 ^ n * L)) := by
  set N : ℝ := (2 : ℝ) ^ n with hN
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL1 : 1 ≤ L := le_trans hn' hL
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hβ' : (β : ℝ) ≤ n := by exact_mod_cast hβ
  set P := c * (N * Real.sqrt B + b2 * B) + K₁ * (((β + 1 + 1 : ℕ) : ℝ) + 1) + K₁ * lam with hP
  have hsum : ∑ j ∈ range (k + 1), T j ≤ (k + 1) * (2 * (c * Real.sqrt N)) +
      P * ∑ j ∈ range (k + 1), q j :=
    calc ∑ j ∈ range (k + 1), T j ≤ ∑ j ∈ range (k + 1), (2 * (c * Real.sqrt N) + P * q j) :=
          sum_le_sum fun j hj => hT j (mem_range.1 hj)
      _ = (k + 1) * (2 * (c * Real.sqrt N)) + P * ∑ j ∈ range (k + 1), q j := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
          push_cast
          ring
  have hsB : Real.sqrt B ≤ 2 * n := by
    have h4 : Real.sqrt (4 * n) ≤ 2 * n := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    exact (Real.sqrt_le_sqrt hB).trans h4
  have hSN : Real.sqrt N ≤ N := sqrt_le_self' hN1
  have hP1 : c * (N * Real.sqrt B + b2 * B) ≤ 18 * c * n * N := by
    have : N * Real.sqrt B + b2 * B ≤ 18 * n * N := by
      have a1 : N * Real.sqrt B ≤ N * (2 * n) := mul_le_mul_of_nonneg_left hsB (by positivity)
      have a2 : b2 * B ≤ (4 * N) * (4 * n) := mul_le_mul hb2 hB hB0 (by positivity)
      nlinarith
    nlinarith
  have hP2 : K₁ * (((β + 1 + 1 : ℕ) : ℝ) + 1) + K₁ * lam ≤ K₁ * (4 + Kl) * L := by
    push_cast
    have : (β : ℝ) + 1 + 1 + 1 + lam ≤ (4 + Kl) * L := by nlinarith
    nlinarith
  have hqs0 : 0 ≤ ∑ j ∈ range (k + 1), q j := sum_nonneg fun j _ => hq0 j
  have hPq : P * ∑ j ∈ range (k + 1), q j ≤ (18 * c * n * N + K₁ * (4 + Kl) * L) *
      (KC * (n : ℝ) ^ 2 * L) := by
    have hP0 : 0 ≤ P := by rw [hP]; positivity
    calc P * ∑ j ∈ range (k + 1), q j ≤ P * (KC * (n : ℝ) ^ 2 * L) :=
          mul_le_mul_of_nonneg_left hqs hP0
      _ ≤ (18 * c * n * N + K₁ * (4 + Kl) * L) * (KC * (n : ℝ) ^ 2 * L) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hP]
          linarith
  have hfirst : ((k : ℝ) + 1) * (2 * (c * Real.sqrt N)) ≤ 8 * c * (N * L) := by
    have h1 : 2 * (c * Real.sqrt N) ≤ 2 * (c * N) := by gcongr
    calc ((k : ℝ) + 1) * (2 * (c * Real.sqrt N)) ≤ ((k : ℝ) + 1) * (2 * (c * N)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (4 * L) * (2 * (c * N)) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = 8 * c * (N * L) := by ring
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn'
  have hNL : 0 ≤ N * L := by positivity
  have e1 : (18 * c * n * N + K₁ * (4 + Kl) * L) * (KC * (n : ℝ) ^ 2 * L) =
      18 * c * KC * ((n : ℝ) ^ 3 * (N * L)) + K₁ * (4 + Kl) * KC * ((n : ℝ) ^ 2 * L * L) := by ring
  have hLL : (n : ℝ) ^ 2 * L * L ≤ (n : ℝ) ^ 3 * (N * L) := by
    have : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn' (by norm_num)
    have h1 : (n : ℝ) ^ 2 * L ≤ (n : ℝ) ^ 3 * N := mul_le_mul this hLN (by linarith) (by positivity)
    nlinarith
  have h8 : 8 * c * (N * L) ≤ 8 * c * ((n : ℝ) ^ 3 * (N * L)) := by
    have : N * L ≤ (n : ℝ) ^ 3 * (N * L) := le_mul_of_one_le_left hNL hn3
    gcongr
  have hK : 0 ≤ K₁ * (4 + Kl) * KC := by positivity
  have h9 : K₁ * (4 + Kl) * KC * ((n : ℝ) ^ 2 * L * L) ≤
      K₁ * (4 + Kl) * KC * ((n : ℝ) ^ 3 * (N * L)) := mul_le_mul_of_nonneg_left hLL hK
  rw [e1] at hPq
  linarith

end

end QAlgLib.LIUUSYN
