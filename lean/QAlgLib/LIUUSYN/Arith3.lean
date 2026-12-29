import QAlgLib.LIUUSYN.StatementPart3
import QAlgLib.LIUUSYN.Arith2

/-!
# LIUUSYN, part 3: the arithmetic of the parameters

App. E1 (p. 21) and App. E2 (pp. 22–24) at the paper's values, with `c₀ = c_s = 1`: the word length
(E1) and its inequality; the block size in both regimes; `ε_l`, `a_l`, `s_l` and `l_*`; the
hypotheses of one level at these values ("The bounds `s_l = O(√D/(nL))` and `D = Ω(N^{1/4})` give
`s_lζ log²(8N) ≤ D/C_A²` and `s_lζ ≤ D`", p. 23); the first correction's factor `α₁ = O(n²L)`; the
contraction (E12); and `J = O(1 + L/n)` (p. 24).
-/

namespace QAlgLib.LIUUSYN

open Filter Topology

noncomputable section

/-! ## Large `n` -/

lemma sqrt_two_pow (n : ℕ) : Real.sqrt ((2 : ℝ) ^ n) = Real.sqrt 2 ^ n := by
  have h0 : 0 ≤ Real.sqrt 2 ^ n := pow_nonneg (Real.sqrt_nonneg 2) n
  have h : (Real.sqrt 2 ^ n) ^ 2 = 2 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [← h, Real.sqrt_sq h0]

lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
  rwa [Real.sqrt_one] at this

/-- For every `K`, `Kn² ≤ √N` from some `n` on. -/
lemma eventually_sq_le (K : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → K * (n : ℝ) ^ 2 ≤ Real.sqrt ((2 : ℝ) ^ n) := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_sqrt_two
  have hK : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (ht (Iio_mem_nhds hK))
  refine ⟨n₀, fun n hn => ?_⟩
  have h : (n : ℝ) ^ 2 / Real.sqrt 2 ^ n < 1 / (|K| + 1) := hn₀ n hn
  have hpos : 0 < Real.sqrt 2 ^ n := pow_pos (by linarith [one_lt_sqrt_two]) n
  rw [div_lt_div_iff₀ hpos (by positivity), one_mul] at h
  rw [sqrt_two_pow]
  calc K * (n : ℝ) ^ 2 ≤ (|K| + 1) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (sq_nonneg _)
    _ = (n : ℝ) ^ 2 * (|K| + 1) := mul_comm _ _
    _ ≤ Real.sqrt 2 ^ n := h.le

lemma sqrt_le_self' {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  have h1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.2 hx
  calc Real.sqrt x = Real.sqrt x * 1 := (mul_one _).symm
    _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = x := Real.mul_self_sqrt (by linarith)

lemma sqrt_pow_le_pow (n : ℕ) : Real.sqrt ((2 : ℝ) ^ n) ≤ 2 ^ n :=
  sqrt_le_self' (one_le_pow₀ (by norm_num))

lemma one_le_sqrt_pow (n : ℕ) : 1 ≤ Real.sqrt ((2 : ℝ) ^ n) :=
  Real.one_le_sqrt.2 (one_le_pow₀ (by norm_num))

/-! ## The tolerances and norm bounds (E2) -/

lemma epsL_pos' (l : ℕ) : 0 < epsL l := by
  unfold epsL
  positivity

lemma epsL_le' (l : ℕ) : epsL l ≤ 1 / 4 := by
  unfold epsL
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  linarith

lemma epsL_succ (l : ℕ) : epsL l = 2 * epsL (l + 1) := by
  unfold epsL
  rw [pow_succ]
  field_simp

lemma aL_nonneg (l : ℕ) : 0 ≤ aL l := by
  cases l with
  | zero => simp only [aL]; positivity
  | succ l => simp only [aL]; exact mul_nonneg (by norm_num) (epsL_pos' l).le

/-- `a_l ≤ 8πε_l` (p. 21). -/
lemma aL_le_eps (l : ℕ) : aL l ≤ 8 * Real.pi * epsL l := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  cases l with
  | zero =>
    simp only [aL, epsL, pow_zero]
    linarith
  | succ l =>
    simp only [aL]
    rw [epsL_succ l]
    have := epsL_pos' (l + 1)
    nlinarith

lemma aL_le_two_pi (l : ℕ) : aL l ≤ 2 * Real.pi := by
  cases l with
  | zero => simp only [aL]; exact le_rfl
  | succ l =>
    simp only [aL]
    have := epsL_le' l
    have := Real.pi_gt_three
    linarith

/-- `πε_l ≤ a_{l+1} = 4ε_l` (p. 23: "`∥H₀^{(l)}∥ ≤ 2∥H^{(l)}∥ ≤ πϵ_{l−1} < a_l`"). -/
lemma pi_eps_le_aL (l : ℕ) : Real.pi * epsL l ≤ aL (l + 1) := by
  simp only [aL]
  have := Real.pi_lt_d2
  have := epsL_pos' l
  nlinarith

lemma aL_succ_eq (l : ℕ) : aL (l + 1) = 1 / 2 ^ l := by
  simp only [aL, epsL]
  field_simp

/-! ## The piece counts (E2) with `c_s = 1` -/

lemma sL_arg_nonneg (β n : ℕ) {L : ℝ} (hL : 0 ≤ L) (l : ℕ) :
    0 ≤ 1 * Real.sqrt (2 ^ β) * aL l / (n * L) := by
  have := aL_nonneg l
  positivity

lemma sL_le (β n : ℕ) {L : ℝ} (hL : 0 ≤ L) (l : ℕ) :
    (sL 1 β n L l : ℝ) ≤ Real.sqrt (2 ^ β) * aL l / (n * L) := by
  unfold sL
  exact (Nat.floor_le (sL_arg_nonneg β n hL l)).trans_eq (by ring)

/-- `s_l ≤ 2π√D/n²` when `L ≥ n ≥ 1`. -/
lemma sL_le' (β : ℕ) {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hnL : (n : ℝ) ≤ L) (l : ℕ) :
    (sL 1 β n L l : ℝ) ≤ 2 * Real.pi * Real.sqrt (2 ^ β) / (n : ℝ) ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 ≤ L := by linarith
  refine (sL_le β n hL l).trans ?_
  have hS := Real.sqrt_nonneg ((2 : ℝ) ^ β)
  have hnL0 : (0 : ℝ) < n * L := mul_pos (by linarith) (by linarith)
  rw [div_le_div_iff₀ hnL0 (by positivity)]
  have h1 : Real.sqrt (2 ^ β) * aL l ≤ Real.sqrt (2 ^ β) * (2 * Real.pi) :=
    mul_le_mul_of_nonneg_left (aL_le_two_pi l) hS
  have h2 : (n : ℝ) ^ 2 ≤ n * L := by nlinarith
  have h3 : 0 ≤ Real.sqrt (2 ^ β) * aL l := mul_nonneg hS (aL_nonneg l)
  calc Real.sqrt (2 ^ β) * aL l * (n : ℝ) ^ 2 ≤ Real.sqrt (2 ^ β) * aL l * (n * L) :=
        mul_le_mul_of_nonneg_left h2 h3
    _ ≤ Real.sqrt (2 ^ β) * (2 * Real.pi) * (n * L) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 * Real.pi * Real.sqrt (2 ^ β) * (n * L) := by ring

lemma sL_eq_zero_iff (β n : ℕ) (L : ℝ) (l : ℕ) :
    sL 1 β n L l = 0 ↔ 1 * Real.sqrt (2 ^ β) * aL l / (n * L) < 1 := by
  unfold sL
  exact Nat.floor_eq_zero

/-- `s_{n+2} = 0`: `√D a_{n+2} ≤ 2^n/2^{n+1} < 1 ≤ nL`. -/
lemma sL_large {β n : ℕ} (hβ : β ≤ n) (hn : 1 ≤ n) {L : ℝ} (hL : 1 ≤ L) :
    sL 1 β n L (n + 2) = 0 := by
  rw [sL_eq_zero_iff, aL_succ_eq]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnL : (1 : ℝ) ≤ n * L := by nlinarith
  have hS : Real.sqrt ((2 : ℝ) ^ β) ≤ 2 ^ n :=
    (sqrt_pow_le_pow β).trans (pow_le_pow_right₀ (by norm_num) hβ)
  have hS0 := Real.sqrt_nonneg ((2 : ℝ) ^ β)
  rw [div_lt_one (by linarith)]
  have h2 : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  have h3 : 1 * Real.sqrt (2 ^ β) * (1 / 2 ^ (n + 1)) ≤ 1 / 2 := by
    rw [one_mul, mul_one_div, div_le_div_iff₀ h2 (by norm_num), pow_succ]
    linarith
  linarith

/-! ## The number of levels -/

/-- **`l_*`** (p. 21) with `c₀ = c_s = 1`: exists, and `l_* ≤ n + 2`. -/
lemma exists_levelCount {n β : ℕ} (hn : 1 ≤ n) (hβ : β ≤ n) {L : ℝ} (hL : 1 ≤ L) :
    ∃ lstar : ℕ, LevelCount 1 1 n L β lstar ∧ lstar ≤ n + 2 ∧
      (L ≤ bigL0 1 n → 1 ≤ sL 1 β n L 0 → 1 ≤ lstar) := by
  by_cases hreg : L ≤ bigL0 1 n
  · have h : ∃ l, sL 1 β n L l = 0 := ⟨n + 2, sL_large hβ hn hL⟩
    refine ⟨Nat.find h, ⟨fun _ => ⟨Nat.find_spec h, fun l hl => Nat.find_min h hl⟩,
      fun hlt => absurd hreg (not_le.2 hlt)⟩, Nat.find_min' h (sL_large hβ hn hL), ?_⟩
    intro _ hs0
    by_contra h0
    have h0' : Nat.find h = 0 := by omega
    have := Nat.find_spec h
    rw [h0'] at this
    omega
  · exact ⟨0, ⟨fun h => absurd h hreg, fun _ => rfl⟩, by omega, fun h => absurd h hreg⟩

/-! ## The block size -/

/-- `L ≤ L₀` (`c₀ = 1`) gives `n⁷L⁸ ≤ N²`. -/
lemma pow8_of_le_bigL0 {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 ≤ L) (h : L ≤ bigL0 1 n) :
    (n : ℝ) ^ 7 * L ^ 8 ≤ ((2 : ℝ) ^ n) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (((2 : ℝ) ^ n) ^ ((1 : ℝ) / 4)) ^ 8 = ((2 : ℝ) ^ n) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h2 : ((n : ℝ) ^ (-(7 : ℝ) / 8)) ^ 8 * (n : ℝ) ^ 7 = 1 := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-(7 : ℝ) / 8)) 8, ← Real.rpow_mul hn'.le,
      ← Real.rpow_natCast (n : ℝ) 7, ← Real.rpow_add hn']
    norm_num
  have hb : 0 ≤ bigL0 1 n := by
    unfold bigL0
    have : (0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 4) := by positivity
    have : (0 : ℝ) ≤ (n : ℝ) ^ (-(7 : ℝ) / 8) := by positivity
    positivity
  have hL8 : L ^ 8 ≤ bigL0 1 n ^ 8 := pow_le_pow_left₀ hL h 8
  have he : (n : ℝ) ^ 7 * bigL0 1 n ^ 8 = ((2 : ℝ) ^ n) ^ 2 := by
    unfold bigL0
    rw [one_mul, mul_pow, h1]
    calc (n : ℝ) ^ 7 * (((2 : ℝ) ^ n) ^ 2 * ((n : ℝ) ^ (-(7 : ℝ) / 8)) ^ 8)
        = ((2 : ℝ) ^ n) ^ 2 * (((n : ℝ) ^ (-(7 : ℝ) / 8)) ^ 8 * (n : ℝ) ^ 7) := by ring
      _ = ((2 : ℝ) ^ n) ^ 2 := by rw [h2, mul_one]
  calc (n : ℝ) ^ 7 * L ^ 8 ≤ (n : ℝ) ^ 7 * bigL0 1 n ^ 8 :=
        mul_le_mul_of_nonneg_left hL8 (by positivity)
    _ = ((2 : ℝ) ^ n) ^ 2 := he

/-- `x = N^{3/7}L^{2/7}` has `x⁷ = N³L²`. -/
lemma xBlk_pow7 {N L : ℝ} (hN : 0 ≤ N) (hL : 0 ≤ L) :
    (N ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7)) ^ 7 = N ^ 3 * L ^ 2 := by
  rw [mul_pow, ← Real.rpow_natCast (N ^ ((3 : ℝ) / 7)), ← Real.rpow_mul hN,
    ← Real.rpow_natCast (L ^ ((2 : ℝ) / 7)), ← Real.rpow_mul hL]
  norm_num

lemma xBlk_nonneg (n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) := by
  have : (0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) := by positivity
  have : (0 : ℝ) ≤ L ^ ((2 : ℝ) / 7) := Real.rpow_nonneg hL _
  positivity

lemma one_le_xBlk (n : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    1 ≤ ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) := by
  have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num)
  have h2 : (1 : ℝ) ≤ L ^ ((2 : ℝ) / 7) := Real.one_le_rpow hL (by norm_num)
  nlinarith

/-- In the level regime, `x = N^{3/7}L^{2/7} ≤ √N`. -/
lemma xBlk_le_sqrt {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 ≤ L) (h : L ≤ bigL0 1 n) :
    ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) ≤ Real.sqrt ((2 : ℝ) ^ n) := by
  set N : ℝ := (2 : ℝ) ^ n with hN
  set x := N ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) with hx
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hx0 : 0 ≤ x := xBlk_nonneg n hL
  have h8 := pow8_of_le_bigL0 hn hL h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn7 : (1 : ℝ) ≤ (n : ℝ) ^ 7 := one_le_pow₀ hn'
  have hL8 : L ^ 8 ≤ N ^ 2 := by
    have : L ^ 8 ≤ (n : ℝ) ^ 7 * L ^ 8 := le_mul_of_one_le_left (by positivity) hn7
    linarith
  have hL4 : L ^ 4 ≤ N := by
    have h' : (L ^ 4) ^ 2 ≤ N ^ 2 := by rw [← pow_mul]; exact hL8
    exact (pow_le_pow_iff_left₀ (by positivity) (by linarith) (by norm_num)).1 h'
  have h7 : x ^ 7 = N ^ 3 * L ^ 2 := xBlk_pow7 (by linarith) hL
  have h14 : (x ^ 2) ^ 7 ≤ N ^ 7 := by
    have e : (x ^ 2) ^ 7 = N ^ 6 * L ^ 4 := by
      rw [← pow_mul, show 2 * 7 = 7 * 2 by norm_num, pow_mul, h7]
      ring
    rw [e]
    calc N ^ 6 * L ^ 4 ≤ N ^ 6 * N := mul_le_mul_of_nonneg_left hL4 (by positivity)
      _ = N ^ 7 := by ring
  have hx2 : x ^ 2 ≤ N :=
    (pow_le_pow_iff_left₀ (by positivity) (by linarith) (by norm_num)).1 h14
  exact (Real.le_sqrt hx0 (by linarith)).2 hx2

/-- **The block size exists** (p. 21) in both regimes, with `c₀ = 1`. -/
lemma exists_blockSize {n : ℕ} (hn : 2 ≤ n) {L : ℝ} (hL : 1 ≤ L) :
    ∃ β τ : ℕ, BlockSize 1 n L β τ := by
  by_cases hreg : L ≤ bigL0 1 n
  · set x := ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) with hx
    have hx1 : 1 ≤ x := one_le_xBlk n hL
    have hxs : x ≤ Real.sqrt ((2 : ℝ) ^ n) := xBlk_le_sqrt (by omega) (by linarith) hreg
    have hex : ∃ τ : ℕ, 1 / 2 * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) ≤ 2 ^ τ := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / 2 * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) *
        L ^ ((2 : ℝ) / 7)) (by norm_num : (1 : ℝ) < 2)
      exact ⟨k, hk.le⟩
    set τ := Nat.find hex with hτdef
    have hlow : 1 / 2 * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) ≤ 2 ^ τ :=
      Nat.find_spec hex
    have hup : (2 : ℝ) ^ τ ≤ x := by
      rcases Nat.eq_zero_or_pos τ with h0 | hpos
      · rw [h0, pow_zero]
        exact hx1
      · have hmin := Nat.find_min hex (show τ - 1 < τ by omega)
        rw [not_le] at hmin
        have e : (2 : ℝ) ^ τ = 2 * 2 ^ (τ - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [e]
        have : 1 / 2 * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) = x / 2 := by
          rw [hx]
          ring
        rw [this] at hmin
        linarith
    have hτn : τ ≤ n := by
      have h1 : (2 : ℝ) ^ τ ≤ 2 ^ n :=
        hup.trans (hxs.trans (sqrt_pow_le_pow n))
      exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
    refine ⟨n - τ, τ, by omega, Or.inl ⟨hreg, hlow, ?_⟩⟩
    have : x ≤ 2 * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) := by
      rw [hx]
      have := xBlk_nonneg n (show (0 : ℝ) ≤ L by linarith)
      nlinarith
    exact hup.trans this
  · set m := min ((2 : ℝ) ^ n) ((n : ℝ) ^ 2 * L ^ 2) with hm
    have hex : ∃ β : ℕ, m ≤ 2 ^ β := ⟨n, min_le_left _ _⟩
    have hβn : Nat.find hex ≤ n := Nat.find_min' hex (min_le_left _ _)
    refine ⟨Nat.find hex, n - Nat.find hex, by omega, Or.inr ⟨not_le.1 hreg, Nat.find_spec hex,
      fun β' hβ' => not_le.1 (Nat.find_min hex hβ')⟩⟩

/-- In the level regime, `D ≥ √N/2`. -/
lemma level_D_ge {n β τ : ℕ} (hβτ : β + τ = n) (hn : 1 ≤ n) {L : ℝ} (hL : 0 ≤ L)
    (hreg : L ≤ bigL0 1 n)
    (hτ : (2 : ℝ) ^ τ ≤ 2 * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7)) :
    Real.sqrt ((2 : ℝ) ^ n) / 2 ≤ 2 ^ β := by
  have hxs := xBlk_le_sqrt hn hL hreg
  have hS := one_le_sqrt_pow n
  have hτ' : (2 : ℝ) ^ τ ≤ 2 * Real.sqrt ((2 : ℝ) ^ n) := by
    have : 2 * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) =
        2 * (((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7)) := by ring
    rw [this] at hτ
    linarith
  have hprod : (2 : ℝ) ^ β * 2 ^ τ = 2 ^ n := by rw [← pow_add, hβτ]
  have hsq : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = 2 ^ n :=
    Real.mul_self_sqrt (by positivity)
  have hβ0 : (0 : ℝ) ≤ 2 ^ β := by positivity
  have key : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) ≤
      Real.sqrt ((2 : ℝ) ^ n) * (2 * 2 ^ β) := by
    calc Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = 2 ^ n := hsq
      _ = 2 ^ β * 2 ^ τ := hprod.symm
      _ ≤ 2 ^ β * (2 * Real.sqrt ((2 : ℝ) ^ n)) := mul_le_mul_of_nonneg_left hτ' hβ0
      _ = Real.sqrt ((2 : ℝ) ^ n) * (2 * 2 ^ β) := by ring
  have := le_of_mul_le_mul_left key (by linarith)
  linarith

/-- In the level regime, `s₀ ≥ 1` (p. 21: "at `l = 0` the argument of the floor in Eq. (E2) is
`Θ(c_sN^{2/7}L^{−8/7}/n)`, at least one for `L ≤ L₀` when `c₀` is sufficiently small"). -/
lemma one_le_s0 {n β τ : ℕ} (hβτ : β + τ = n) (hn : 1 ≤ n) {L : ℝ} (hL : 1 ≤ L)
    (hreg : L ≤ bigL0 1 n)
    (hτ : (2 : ℝ) ^ τ ≤ 2 * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7)) :
    1 ≤ sL 1 β n L 0 := by
  set N : ℝ := (2 : ℝ) ^ n with hN
  set x := N ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) with hx
  have hL0 : 0 ≤ L := by linarith
  have hx0 : 0 ≤ x := xBlk_nonneg n hL0
  have hx1 : 1 ≤ x := one_le_xBlk n hL
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  have h8 := pow8_of_le_bigL0 hn hL0 hreg
  have h7 : x ^ 7 = N ^ 3 * L ^ 2 := xBlk_pow7 (by linarith) hL0
  -- `n²L²x ≤ 2π²N`, from the seventh powers
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hkey : (n : ℝ) ^ 2 * L ^ 2 * x ≤ 2 * Real.pi ^ 2 * N := by
    have e : ((n : ℝ) ^ 2 * L ^ 2 * x) ^ 7 = ((n : ℝ) ^ 7 * L ^ 8) ^ 2 * N ^ 3 := by
      rw [mul_pow, h7]
      ring
    have h1 : ((n : ℝ) ^ 7 * L ^ 8) ^ 2 * N ^ 3 ≤ N ^ 7 := by
      calc ((n : ℝ) ^ 7 * L ^ 8) ^ 2 * N ^ 3 ≤ (N ^ 2) ^ 2 * N ^ 3 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h8 2) (by positivity)
        _ = N ^ 7 := by ring
    have h2 : N ^ 7 ≤ (2 * Real.pi ^ 2 * N) ^ 7 := by
      apply pow_le_pow_left₀ (by linarith)
      have : (1 : ℝ) ≤ 2 * Real.pi ^ 2 := by nlinarith
      nlinarith
    have h3 : ((n : ℝ) ^ 2 * L ^ 2 * x) ^ 7 ≤ (2 * Real.pi ^ 2 * N) ^ 7 := by
      rw [e]
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h3
  -- `D ≥ N/(2x)`
  have hτ' : (2 : ℝ) ^ τ ≤ 2 * x := by
    have : 2 * N ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) = 2 * x := by rw [hx]; ring
    linarith
  have hprod : (2 : ℝ) ^ β * 2 ^ τ = N := by rw [hN, ← pow_add, hβτ]
  have hD : N ≤ 2 ^ β * (2 * x) := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_left hτ' (by positivity)
  -- `(nL)² ≤ 4π²D`
  have hsq : ((n : ℝ) * L) ^ 2 ≤ (2 * Real.pi) ^ 2 * 2 ^ β := by
    have e1 : ((n : ℝ) * L) ^ 2 * (2 * x) = 2 * ((n : ℝ) ^ 2 * L ^ 2 * x) := by ring
    have e2 : (2 * Real.pi) ^ 2 * 2 ^ β * (2 * x) = 2 * Real.pi ^ 2 * (2 * (2 ^ β * (2 * x))) := by
      ring
    have h4 : ((n : ℝ) * L) ^ 2 * (2 * x) ≤ (2 * Real.pi) ^ 2 * 2 ^ β * (2 * x) := by
      rw [e1, e2]
      have : 2 * Real.pi ^ 2 * N ≤ 2 * Real.pi ^ 2 * (2 ^ β * (2 * x)) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
      linarith
    exact le_of_mul_le_mul_right h4 (by linarith)
  have hnL : (n : ℝ) * L ≤ 2 * Real.pi * Real.sqrt (2 ^ β) := by
    have h5 : Real.sqrt (((n : ℝ) * L) ^ 2) ≤ Real.sqrt ((2 * Real.pi) ^ 2 * 2 ^ β) :=
      Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)] at h5
  -- the floor
  unfold sL
  apply Nat.floor_pos.2
  rw [le_div_iff₀ (by positivity)]
  simp only [one_mul, aL]
  calc (n : ℝ) * L ≤ 2 * Real.pi * Real.sqrt (2 ^ β) := hnL
    _ = Real.sqrt (2 ^ β) * (2 * Real.pi) := by ring

/-! ## The word length (E1) -/

/-- **(E1)** (p. 21): with `B = 3n + ⌈log₂(9216π²C_A log(8N))⌉`,
`9216π²C_A b√D log(8N) 2^{−B} ≤ N^{−2}` ("Since `b√D = √(Nb) ≤ N`, this choice gives …"). -/
lemma wordLength_E1 {CA : ℝ} (hCA : 1 ≤ CA) (β τ : ℕ) :
    9216 * Real.pi ^ 2 * CA * 2 ^ τ * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) /
      2 ^ wordLength CA (β + τ) ≤ 1 / ((2 : ℝ) ^ (β + τ)) ^ 2 := by
  set N : ℝ := (2 : ℝ) ^ (β + τ) with hN
  set X : ℝ := 9216 * Real.pi ^ 2 * CA * Real.log (8 * 2 ^ (β + τ)) with hX
  have hL8 := log_eight_pos (β + τ)
  have hX0 : 0 < X := by
    have := Real.pi_pos
    rw [hX]
    have : (0 : ℝ) < CA := by linarith
    positivity
  have hN0 : 0 < N := by positivity
  -- `2^B ≥ N³ X`
  have hceil : X ≤ (2 : ℝ) ^ ⌈Real.logb 2 X⌉₊ := by
    have h1 : Real.logb 2 X ≤ (⌈Real.logb 2 X⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (2 : ℝ) ^ Real.logb 2 X ≤ (2 : ℝ) ^ ((⌈Real.logb 2 X⌉₊ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    rwa [Real.rpow_logb (by norm_num) (by norm_num) hX0, Real.rpow_natCast] at h2
  have hB : N ^ 3 * X ≤ (2 : ℝ) ^ wordLength CA (β + τ) := by
    have e : (2 : ℝ) ^ wordLength CA (β + τ) = N ^ 3 * 2 ^ ⌈Real.logb 2 X⌉₊ := by
      unfold wordLength
      rw [← hX, pow_add, hN, ← pow_mul, Nat.mul_comm]
    rw [e]
    exact mul_le_mul_of_nonneg_left hceil (by positivity)
  -- `b√D ≤ N`
  have hbD : (2 : ℝ) ^ τ * Real.sqrt (2 ^ β) ≤ N := by
    have := sqrt_pow_le_pow β
    calc (2 : ℝ) ^ τ * Real.sqrt (2 ^ β) ≤ 2 ^ τ * 2 ^ β :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = N := by rw [hN, ← pow_add, add_comm]
  have e : 9216 * Real.pi ^ 2 * CA * 2 ^ τ * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) =
      X * ((2 : ℝ) ^ τ * Real.sqrt (2 ^ β)) := by rw [hX]; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc X * ((2 : ℝ) ^ τ * Real.sqrt (2 ^ β)) * N ^ 2 ≤ X * N * N ^ 2 := by
        have : 0 ≤ X * N ^ 2 := by positivity
        nlinarith
    _ = N ^ 3 * X := by ring
    _ ≤ (2 : ℝ) ^ wordLength CA (β + τ) := hB

/-- `ρ ≤ 16παb2^{−B} ≤ α/N²` (p. 24: "By Eq. (E1), `ρ_j ≤ N^{−2}α_j`"). -/
lemma rho_factor_le {CA : ℝ} (hCA : 1 ≤ CA) (β τ : ℕ) :
    16 * Real.pi * 2 ^ τ / 2 ^ wordLength CA (β + τ) ≤ 1 / ((2 : ℝ) ^ (β + τ)) ^ 2 := by
  have hE1 := wordLength_E1 hCA β τ
  have hS := one_le_sqrt_pow β
  have hL8 : (2 : ℝ) < Real.log (8 * 2 ^ (β + τ)) := by
    have h := Real.log_two_gt_d9
    rw [log_eight_eq]
    have : (0 : ℝ) ≤ ((β + τ : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpi := Real.pi_gt_three
  have hb : (0 : ℝ) ≤ 2 ^ τ / 2 ^ wordLength CA (β + τ) := by positivity
  have hk : 16 * Real.pi ≤ 9216 * Real.pi ^ 2 * CA * Real.sqrt (2 ^ β) *
      Real.log (8 * 2 ^ (β + τ)) := by
    have h1 : (1 : ℝ) ≤ CA * Real.sqrt (2 ^ β) := by nlinarith
    have h2 : 16 * Real.pi ≤ 9216 * Real.pi ^ 2 * 2 := by nlinarith
    have h3 : 9216 * Real.pi ^ 2 * 2 ≤ 9216 * Real.pi ^ 2 * (CA * Real.sqrt (2 ^ β)) *
        Real.log (8 * 2 ^ (β + τ)) := by
      have : (2 : ℝ) ≤ CA * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) := by nlinarith
      have h9 : (0 : ℝ) ≤ 9216 * Real.pi ^ 2 := by positivity
      nlinarith
    calc 16 * Real.pi ≤ 9216 * Real.pi ^ 2 * 2 := h2
      _ ≤ 9216 * Real.pi ^ 2 * (CA * Real.sqrt (2 ^ β)) * Real.log (8 * 2 ^ (β + τ)) := h3
      _ = 9216 * Real.pi ^ 2 * CA * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) := by ring
  calc 16 * Real.pi * 2 ^ τ / 2 ^ wordLength CA (β + τ) =
        16 * Real.pi * (2 ^ τ / 2 ^ wordLength CA (β + τ)) := by ring
    _ ≤ 9216 * Real.pi ^ 2 * CA * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) *
        (2 ^ τ / 2 ^ wordLength CA (β + τ)) := mul_le_mul_of_nonneg_right hk hb
    _ = 9216 * Real.pi ^ 2 * CA * 2 ^ τ * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) /
        2 ^ wordLength CA (β + τ) := by ring
    _ ≤ 1 / ((2 : ℝ) ^ (β + τ)) ^ 2 := hE1

/-- **(E12)** (p. 24): if `‖G₀‖ ≤ πρ` with `ρ ≤ 16παb2^{−B}`, the next factor
`2C_A√D‖G₀‖log(8N)` is at most `α/N²`. -/
lemma e12_step {CA : ℝ} (hCA : 1 ≤ CA) (β τ : ℕ) {α g : ℝ} (hα : 0 ≤ α)
    (hg : g ≤ Real.pi * (16 * Real.pi * 2 ^ τ / 2 ^ wordLength CA (β + τ) * α)) :
    2 * CA * Real.sqrt (2 ^ β) * g * Real.log (8 * 2 ^ (β + τ)) ≤
      α / ((2 : ℝ) ^ (β + τ)) ^ 2 := by
  have hE1 := wordLength_E1 hCA β τ
  have hL8 := (log_eight_pos (β + τ)).le
  have hk : 0 ≤ 2 * CA * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) := by
    have : (0 : ℝ) ≤ CA := by linarith
    positivity
  have h1 : 2 * CA * Real.sqrt (2 ^ β) * g * Real.log (8 * 2 ^ (β + τ)) ≤
      2 * CA * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) *
        (Real.pi * (16 * Real.pi * 2 ^ τ / 2 ^ wordLength CA (β + τ) * α)) := by
    have := mul_le_mul_of_nonneg_left hg hk
    linarith
  have e : 2 * CA * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) *
      (Real.pi * (16 * Real.pi * 2 ^ τ / 2 ^ wordLength CA (β + τ) * α)) =
      α / 288 * (9216 * Real.pi ^ 2 * CA * 2 ^ τ * Real.sqrt (2 ^ β) *
        Real.log (8 * 2 ^ (β + τ)) / 2 ^ wordLength CA (β + τ)) := by ring
  rw [e] at h1
  have h2 : α / 288 * (9216 * Real.pi ^ 2 * CA * 2 ^ τ * Real.sqrt (2 ^ β) *
      Real.log (8 * 2 ^ (β + τ)) / 2 ^ wordLength CA (β + τ)) ≤
      α / 288 * (1 / ((2 : ℝ) ^ (β + τ)) ^ 2) :=
    mul_le_mul_of_nonneg_left hE1 (by positivity)
  have h3 : α / 288 * (1 / ((2 : ℝ) ^ (β + τ)) ^ 2) ≤ α / ((2 : ℝ) ^ (β + τ)) ^ 2 := by
    have hN : (0 : ℝ) < ((2 : ℝ) ^ (β + τ)) ^ 2 := by positivity
    rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) hN]
    nlinarith
  linarith

/-! ## The hypotheses of one level at the paper's values -/

/-- The arithmetic of p. 23 ("The bounds `s_l = O(√D/(nL))` and `D = Ω(N^{1/4})` give
`s_lζ log²(8N) ≤ D/C_A²`"): with `s ≤ 2πS/n²`, `ζ ≤ 2(n + 3)`, `log(8N) ≤ n + 3` and
`256πC_A²n ≤ S = √D`. -/
lemma level_arith {CA s S n ζ L8 : ℝ} (hCA : 1 ≤ CA) (hn : 1 ≤ n)
    (hs : s ≤ 2 * Real.pi * S / n ^ 2) (hK : 256 * Real.pi * CA ^ 2 * n ≤ S) (hζ0 : 0 ≤ ζ)
    (hζ : ζ ≤ 2 * (n + 3)) (hL0 : 0 ≤ L8) (hL8 : L8 ≤ n + 3) :
    s * ζ * L8 ^ 2 ≤ S ^ 2 / CA ^ 2 := by
  have hpi := Real.pi_pos
  have hS0 : 0 ≤ S := le_trans (by positivity) hK
  have hn2 : 0 < n ^ 2 := by positivity
  have h1 : s * ζ * L8 ^ 2 ≤ 2 * Real.pi * S / n ^ 2 * (2 * (n + 3)) * (n + 3) ^ 2 :=
    mul_le_mul (mul_le_mul hs hζ hζ0 (by positivity)) (pow_le_pow_left₀ hL0 hL8 2)
      (sq_nonneg _) (by positivity)
  have h3 : (n + 3) ^ 3 ≤ 64 * n ^ 3 := by
    have : n + 3 ≤ 4 * n := by linarith
    calc (n + 3) ^ 3 ≤ (4 * n) ^ 3 := pow_le_pow_left₀ (by linarith) this 3
      _ = 64 * n ^ 3 := by ring
  have h2 : 2 * Real.pi * S / n ^ 2 * (2 * (n + 3)) * (n + 3) ^ 2 ≤ 256 * Real.pi * S * n := by
    have e : 2 * Real.pi * S / n ^ 2 * (2 * (n + 3)) * (n + 3) ^ 2 =
        4 * Real.pi * S * (n + 3) ^ 3 / n ^ 2 := by ring
    rw [e, div_le_iff₀ hn2]
    calc 4 * Real.pi * S * (n + 3) ^ 3 ≤ 4 * Real.pi * S * (64 * n ^ 3) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 256 * Real.pi * S * n * n ^ 2 := by ring
  have h4 : 256 * Real.pi * S * n ≤ S ^ 2 / CA ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc 256 * Real.pi * S * n * CA ^ 2 = S * (256 * Real.pi * CA ^ 2 * n) := by ring
      _ ≤ S * S := mul_le_mul_of_nonneg_left hK hS0
      _ = S ^ 2 := by ring
  linarith

/-- **The level's parameter hypotheses** (p. 23: "`s_l ≤ N`", "`s_lζ log²(8N) ≤ D/C_A²` and
`s_lζ ≤ D`") at `c_s = 1`, when `D ≥ (256πC_A²n)²` and `n ≥ 6`. -/
lemma level_hyps {CA : ℝ} (hCA : 1 ≤ CA) {n β : ℕ} (hβ : β ≤ n) (hn : 6 ≤ n) {L : ℝ}
    (hnL : (n : ℝ) ≤ L) (hD : (256 * Real.pi * CA ^ 2 * n) ^ 2 ≤ (2 : ℝ) ^ β) (l : ℕ) :
    (sL 1 β n L l : ℝ) ≤ 2 ^ n ∧
      (sL 1 β n L l : ℝ) * zeta n * Real.log (8 * 2 ^ n) ^ 2 ≤ 2 ^ β / CA ^ 2 ∧
      (sL 1 β n L l : ℝ) * zeta n ≤ 2 ^ β := by
  have hn1 : 1 ≤ n := by omega
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := sL_le' β hn1 hnL l
  have hs0 : (0 : ℝ) ≤ sL 1 β n L l := Nat.cast_nonneg _
  set S := Real.sqrt ((2 : ℝ) ^ β) with hSdef
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSS : S ^ 2 = 2 ^ β := Real.sq_sqrt (by positivity)
  have hpi := Real.pi_pos
  have hK : 256 * Real.pi * CA ^ 2 * n ≤ S := by
    rw [hSdef]
    exact (Real.le_sqrt (by positivity) (by positivity)).2 hD
  have hζ := zeta_le' n
  have hζ0 := (zeta_pos n).le
  have hL8 := log_eight_le n
  have hL80 := (log_eight_pos n).le
  have h2 : (sL 1 β n L l : ℝ) * zeta n * Real.log (8 * 2 ^ n) ^ 2 ≤ 2 ^ β / CA ^ 2 := by
    rw [← hSS]
    exact level_arith hCA (by linarith) hs hK hζ0 hζ hL80 hL8
  refine ⟨?_, h2, ?_⟩
  · -- `s ≤ 2πS/n² ≤ 2π√N ≤ N`
    have hSN : S ≤ Real.sqrt ((2 : ℝ) ^ n) :=
      Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) hβ)
    have hN8 : (8 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ n) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have : (2 : ℝ) ^ 6 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
      norm_num at this ⊢
      linarith
    have hsq : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = 2 ^ n :=
      Real.mul_self_sqrt (by positivity)
    have hpi4 := Real.pi_lt_d2
    have h1 : 2 * Real.pi * S / (n : ℝ) ^ 2 ≤ 2 * Real.pi * S := by
      apply div_le_self (by positivity)
      nlinarith
    calc (sL 1 β n L l : ℝ) ≤ 2 * Real.pi * S / (n : ℝ) ^ 2 := hs
      _ ≤ 2 * Real.pi * S := h1
      _ ≤ 8 * Real.sqrt ((2 : ℝ) ^ n) := by nlinarith
      _ ≤ Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_right hN8 (Real.sqrt_nonneg _)
      _ = 2 ^ n := hsq
  · -- `sζ ≤ sζ log²(8N) ≤ D/C_A² ≤ D`
    have hlog1 : 1 ≤ Real.log (8 * 2 ^ n) ^ 2 := by
      have h := Real.log_two_gt_d9
      have e := log_eight_eq n
      have : (1 : ℝ) ≤ Real.log (8 * 2 ^ n) := by
        rw [e]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      nlinarith
    have hsz : 0 ≤ (sL 1 β n L l : ℝ) * zeta n := by positivity
    have hCA2 : 1 ≤ CA ^ 2 := one_le_pow₀ hCA
    have hD0 : (0 : ℝ) ≤ 2 ^ β := by positivity
    calc (sL 1 β n L l : ℝ) * zeta n ≤ (sL 1 β n L l : ℝ) * zeta n * Real.log (8 * 2 ^ n) ^ 2 :=
          le_mul_of_one_le_right hsz hlog1
      _ ≤ 2 ^ β / CA ^ 2 := h2
      _ ≤ 2 ^ β := div_le_self hD0 hCA2

/-- In the level regime, the condition `D ≥ (256πC_A²n)²` of `level_hyps` holds when
`2(256πC_A²)²n² ≤ √N`. -/
lemma level_D_large {CA : ℝ} {n β : ℕ} (hD : Real.sqrt ((2 : ℝ) ^ n) / 2 ≤ 2 ^ β)
    (hbig : 2 * (256 * Real.pi * CA ^ 2) ^ 2 * (n : ℝ) ^ 2 ≤ Real.sqrt ((2 : ℝ) ^ n)) :
    (256 * Real.pi * CA ^ 2 * n) ^ 2 ≤ (2 : ℝ) ^ β := by
  have e : (256 * Real.pi * CA ^ 2 * n) ^ 2 = (256 * Real.pi * CA ^ 2) ^ 2 * (n : ℝ) ^ 2 := by ring
  rw [e]
  linarith

/-! ## The first correction's factor (p. 24) -/

/-- "If levels were used, `s_{l_*} = 0` gives `‖G_{0,1}‖ ≤ a_{l_*} < nL/(c_s√D)`; … the
flattening bound gives `α₁ = O(n²L)`": `2C_A√D g log(8N) ≤ 8C_An²L` when `√D g ≤ nL`. -/
lemma alpha1_levels {CA S g : ℝ} {n : ℕ} (hCA : 1 ≤ CA) (hn : 1 ≤ n) {L : ℝ} (hL : 0 ≤ L)
    (h : S * g ≤ n * L) :
    2 * CA * S * g * Real.log (8 * 2 ^ n) ≤ 8 * CA * (n : ℝ) ^ 2 * L := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL8 := log_eight_le n
  have hL80 := (log_eight_pos n).le
  have h4 : Real.log (8 * 2 ^ n) ≤ 4 * n := by linarith
  have hCA0 : (0 : ℝ) ≤ CA := by linarith
  calc 2 * CA * S * g * Real.log (8 * 2 ^ n) = 2 * CA * (S * g) * Real.log (8 * 2 ^ n) := by ring
    _ ≤ 2 * CA * (n * L) * Real.log (8 * 2 ^ n) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) hL80
    _ ≤ 2 * CA * (n * L) * (4 * n) := by
        apply mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 8 * CA * (n : ℝ) ^ 2 * L := by ring

/-- "otherwise `‖G_{0,1}‖ ≤ 2π` and `√D ≤ √2 nL`": `2C_A√D g log(8N) ≤ 80C_An²L`. -/
lemma alpha1_corr {CA g : ℝ} {n β : ℕ} (hCA : 1 ≤ CA) (hn : 1 ≤ n) {L : ℝ} (hL : 0 ≤ L)
    (hD : (2 : ℝ) ^ β ≤ 2 * ((n : ℝ) ^ 2 * L ^ 2)) (hg0 : 0 ≤ g) (hg : g ≤ 2 * Real.pi) :
    2 * CA * Real.sqrt (2 ^ β) * g * Real.log (8 * 2 ^ n) ≤ 80 * CA * (n : ℝ) ^ 2 * L := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL8 := log_eight_le n
  have hL80 := (log_eight_pos n).le
  have h4 : Real.log (8 * 2 ^ n) ≤ 4 * n := by linarith
  have hCA0 : (0 : ℝ) ≤ CA := by linarith
  have hS : Real.sqrt (2 ^ β) ≤ 3 / 2 * (n * L) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hpi := Real.pi_lt_d2
  have hS0 := Real.sqrt_nonneg ((2 : ℝ) ^ β)
  calc 2 * CA * Real.sqrt (2 ^ β) * g * Real.log (8 * 2 ^ n)
      ≤ 2 * CA * (3 / 2 * (n * L)) * (2 * Real.pi) * (4 * n) := by
        apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity)) hg hg0
          (by positivity)) h4 hL80 (by positivity)
    _ = 24 * Real.pi * CA * (n : ℝ) ^ 2 * L := by ring
    _ ≤ 80 * CA * (n : ℝ) ^ 2 * L := by
        have : (0 : ℝ) ≤ CA * (n : ℝ) ^ 2 * L := by positivity
        nlinarith

/-- In the corrections-only regime, `D ≤ 2n²L²` (`D` is the least power of two at least
`min{N, n²L²}`). -/
lemma corr_D_le {n β : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 1 ≤ L)
    (hmin : ∀ β' : ℕ, β' < β → (2 : ℝ) ^ β' < min ((2 : ℝ) ^ n) ((n : ℝ) ^ 2 * L ^ 2)) :
    (2 : ℝ) ^ β ≤ 2 * ((n : ℝ) ^ 2 * L ^ 2) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * L ^ 2 := by
    have := one_le_pow₀ (n := 2) hn'
    have := one_le_pow₀ (n := 2) hL
    nlinarith
  rcases Nat.eq_zero_or_pos β with h0 | hpos
  · rw [h0, pow_zero]
    linarith
  · have h := hmin (β - 1) (by omega)
    have h2 : (2 : ℝ) ^ (β - 1) < (n : ℝ) ^ 2 * L ^ 2 := lt_of_lt_of_le h (min_le_right _ _)
    have e : (2 : ℝ) ^ β = 2 * 2 ^ (β - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [e]
    linarith

/-! ## The number of corrections (p. 24) -/

/-- **`J = O(1 + L/n)`** (p. 24: "the stopping test is satisfied whenever `j ≥ 1` and
`2j log N ≥ log(8α₁/ε)`. Together with `α₁ ≤ Cn²N` and `L = n + log₂(1/ε)`, this gives
`J = O(1 + L/n)`"): with `J = 1 + ⌈L/n⌉`, `C₁n²L/N^{2J} ≤ ε/8` when `8C₁n² ≤ √N` and `L ≤ N`. -/
lemma corrections_suffice {C₁ : ℝ} {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < 1 / 2) (hLN : bigL n ε ≤ 2 ^ n)
    (hbig : 8 * C₁ * (n : ℝ) ^ 2 ≤ Real.sqrt ((2 : ℝ) ^ n)) :
    C₁ * (n : ℝ) ^ 2 * bigL n ε / (((2 : ℝ) ^ n) ^ 2) ^ (1 + ⌈bigL n ε / n⌉₊) ≤ ε / 8 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set y := Real.logb 2 (1 / ε) with hy
  have hL : bigL n ε = n + y := rfl
  have hy0 : 0 ≤ y := by
    rw [hy]
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ hε]
    linarith
  have hY : (2 : ℝ) ^ y = 1 / ε := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  set J := 1 + ⌈bigL n ε / n⌉₊ with hJ
  -- `2nJ ≥ 4n + 2y`
  have hJexp : 4 * (n : ℝ) + 2 * y ≤ ((2 * n * J : ℕ) : ℝ) := by
    have hc : bigL n ε / n ≤ (⌈bigL n ε / n⌉₊ : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hnpos] at hc
    have e : ((2 * n * J : ℕ) : ℝ) = 2 * n + 2 * ((⌈bigL n ε / n⌉₊ : ℝ) * n) := by
      rw [hJ]
      push_cast
      ring
    rw [e]
    have hL' : bigL n ε = n + y := hL
    linarith
  have hpowJ : (2 : ℝ) ^ (4 * (n : ℝ) + 2 * y) ≤ (((2 : ℝ) ^ n) ^ 2) ^ J := by
    have e : (((2 : ℝ) ^ n) ^ 2) ^ J = (2 : ℝ) ^ ((2 * n * J : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, ← pow_mul, ← pow_mul]
      ring_nf
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hJexp
  have hsplit : (2 : ℝ) ^ (4 * (n : ℝ) + 2 * y) = ((2 : ℝ) ^ n) ^ 4 * ((2 : ℝ) ^ y) ^ 2 := by
    rw [Real.rpow_add (by norm_num), ← Real.rpow_natCast 2 n, ← Real.rpow_natCast _ 4,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ y) 2,
      ← Real.rpow_mul (by norm_num)]
    norm_num
    ring_nf
  -- `8C₁n²L ≤ N⁴/ε`
  have hN1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hsqN : Real.sqrt ((2 : ℝ) ^ n) ≤ 2 ^ n := sqrt_pow_le_pow n
  have hY1 : 1 ≤ (2 : ℝ) ^ y := Real.one_le_rpow (by norm_num) hy0
  have hkey : 8 * (C₁ * (n : ℝ) ^ 2 * bigL n ε) ≤ ((2 : ℝ) ^ n) ^ 4 * (2 : ℝ) ^ y := by
    have h1 : 8 * (C₁ * (n : ℝ) ^ 2 * bigL n ε) ≤ (2 : ℝ) ^ n * 2 ^ n := by
      have hL0 : 0 ≤ bigL n ε := by rw [hL]; linarith
      calc 8 * (C₁ * (n : ℝ) ^ 2 * bigL n ε) = 8 * C₁ * (n : ℝ) ^ 2 * bigL n ε := by ring
        _ ≤ 2 ^ n * bigL n ε := by
            apply mul_le_mul_of_nonneg_right (hbig.trans hsqN) hL0
        _ ≤ 2 ^ n * 2 ^ n := mul_le_mul_of_nonneg_left hLN (by positivity)
    have h2 : (2 : ℝ) ^ n * 2 ^ n ≤ ((2 : ℝ) ^ n) ^ 4 := by
      have : ((2 : ℝ) ^ n) ^ 4 = (2 ^ n * 2 ^ n) * (2 ^ n * 2 ^ n) := by ring
      rw [this]
      exact le_mul_of_one_le_right (by positivity) (by nlinarith)
    calc 8 * (C₁ * (n : ℝ) ^ 2 * bigL n ε) ≤ ((2 : ℝ) ^ n) ^ 4 := h1.trans h2
      _ ≤ ((2 : ℝ) ^ n) ^ 4 * (2 : ℝ) ^ y := le_mul_of_one_le_right (by positivity) hY1
  have hNJ : 0 < (((2 : ℝ) ^ n) ^ 2) ^ J := by positivity
  rw [div_le_div_iff₀ hNJ (by norm_num)]
  have hεY : ε * (2 : ℝ) ^ y = 1 := by rw [hY]; field_simp
  calc C₁ * (n : ℝ) ^ 2 * bigL n ε * 8 = 8 * (C₁ * (n : ℝ) ^ 2 * bigL n ε) * (ε * 2 ^ y) := by
        rw [hεY]; ring
    _ ≤ ((2 : ℝ) ^ n) ^ 4 * (2 : ℝ) ^ y * (ε * 2 ^ y) :=
        mul_le_mul_of_nonneg_right hkey (by positivity)
    _ = ε * (((2 : ℝ) ^ n) ^ 4 * ((2 : ℝ) ^ y) ^ 2) := by ring
    _ = ε * (2 : ℝ) ^ (4 * (n : ℝ) + 2 * y) := by rw [hsplit]
    _ ≤ ε * (((2 : ℝ) ^ n) ^ 2) ^ J := mul_le_mul_of_nonneg_left hpowJ hε.le

/-- `J = 1 + ⌈L/n⌉ ≤ 2(1 + L/n)`. -/
lemma corrections_count {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 ≤ L) :
    ((1 + ⌈L / n⌉₊ : ℕ) : ℝ) ≤ 2 * (1 + L / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ L / n := by positivity
  have h := Nat.ceil_lt_add_one h0
  push_cast
  linarith

end

end QAlgLib.LIUUSYN
