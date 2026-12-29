import QAlgLib.LIUUSYN.StatementPart3
import QAlgLib.LIUUSYN.Sanity

/-!
# LIUUSYN, part 3: the hypotheses can hold together

`AGENTS.md` §4 (well-formedness). The hypotheses of `StatementPart3` are those of the target:
`n ≥ n₀`, `0 < ε < 1/2`, `L ≤ N` and `U` unitary. `Sanity.lean` shows they hold together for every
`n ≥ 2`, down to `L = N`; `part3_hyps` restates this. Everything else in `StatementPart3` is a
conclusion. This file also checks that the parameters are not degenerate, and that neither regime
of the block size is empty, whatever constant `c₀ > 0` the proof chooses:

* `wordLength_ge`: (E1)'s word length is at least `3n + 3` when `C_A ≥ 1` (part 2's `3n + 3 ≤ B`).
* `epsL_pos`, `epsL_le`, `aL_pos`, `aL_le`: `0 < ε_l ≤ 1/4` and `0 < a_l ≤ 8πε_l`, part 2's
  hypotheses on `e` and `a`.
* `bigL0_pos`: `L₀ > 0` for `n ≥ 1`.
* `level_regime`: for every `c₀ > 0`, from some `n` on, `ε = 1/4` has `L ≤ L₀`: the level stage is
  used for some inputs of every large size.
* `corr_regime`: for every `c₀ > 0`, from some `n` on, the smallest `ε` of the range (`L = N`) has
  `L > L₀`: the corrections-only regime occurs too.
-/

namespace QAlgLib.LIUUSYN.SanityPart3

open Matrix QAlgLib.CIRCUIT Filter Topology

noncomputable section

/-- **The hypotheses of part 3 hold together** for every `n ≥ 2` (`ε = 1/4`, `U = I`). -/
theorem part3_hyps (n : ℕ) (hn : 2 ≤ n) :
    (0 : ℝ) < 1 / 4 ∧ (1 : ℝ) / 4 < 1 / 2 ∧ bigL n (1 / 4) ≤ 2 ^ n ∧
      (1 : Op n) ∈ unitaryGroup (Qubits n) ℂ := by
  obtain ⟨h1, h2, h3, h4⟩ := theorem4_range n hn
  exact ⟨h2, h3, h4, h1⟩

/-- `log 8 > 2`. -/
theorem two_lt_log_eight : (2 : ℝ) < Real.log 8 := by
  have h := Real.log_two_gt_d9
  have e : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  rw [e]
  linarith

/-- **(E1)'s word length** is at least `3n + 3` for `C_A ≥ 1`: `9216π²C_A log(8N) ≥ 8`. -/
theorem wordLength_ge (CA : ℝ) (hCA : 1 ≤ CA) (n : ℕ) : 3 * n + 3 ≤ wordLength CA n := by
  unfold wordLength
  have h8 : (8 : ℝ) ≤ 8 * 2 ^ n := by
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    linarith
  have hlog : (2 : ℝ) < Real.log (8 * 2 ^ n) :=
    lt_of_lt_of_le two_lt_log_eight (Real.log_le_log (by norm_num) h8)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hX : (8 : ℝ) ≤ 9216 * Real.pi ^ 2 * CA * Real.log (8 * 2 ^ n) := by
    have a1 : (9216 : ℝ) * 9 ≤ 9216 * Real.pi ^ 2 := by linarith
    have a2 : (9216 : ℝ) * 9 * 1 ≤ 9216 * Real.pi ^ 2 * CA :=
      mul_le_mul a1 hCA (by norm_num) (by positivity)
    have a3 : (9216 : ℝ) * 9 * 1 * 2 ≤ 9216 * Real.pi ^ 2 * CA * Real.log (8 * 2 ^ n) :=
      mul_le_mul a2 hlog.le (by norm_num) (by positivity)
    linarith
  have h3 : (3 : ℝ) ≤ Real.logb 2 (9216 * Real.pi ^ 2 * CA * Real.log (8 * 2 ^ n)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    norm_num
    linarith
  have h4 : (3 : ℕ) ≤ ⌈Real.logb 2 (9216 * Real.pi ^ 2 * CA * Real.log (8 * 2 ^ n))⌉₊ := by
    have := Nat.le_ceil (Real.logb 2 (9216 * Real.pi ^ 2 * CA * Real.log (8 * 2 ^ n)))
    exact_mod_cast h3.trans this
  omega

theorem epsL_pos (l : ℕ) : 0 < epsL l := by
  unfold epsL
  positivity

theorem epsL_le (l : ℕ) : epsL l ≤ 1 / 4 := by
  unfold epsL
  have : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem aL_pos (l : ℕ) : 0 < aL l := by
  cases l with
  | zero => simp only [aL]; positivity
  | succ l => simp only [aL]; exact mul_pos (by norm_num) (epsL_pos l)

/-- `a_l ≤ 8πε_l`: `a₀ = 2π = 8π/4` and `a_{l+1} = 4ε_l = 8ε_{l+1}`. -/
theorem aL_le (l : ℕ) : aL l ≤ 8 * Real.pi * epsL l := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  cases l with
  | zero =>
    simp only [aL, epsL, pow_zero]
    linarith
  | succ l =>
    simp only [aL]
    have e : epsL l = 2 * epsL (l + 1) := by
      unfold epsL
      rw [pow_succ]
      field_simp
    rw [e]
    have := epsL_pos (l + 1)
    nlinarith

/-- `L₀ > 0` for `n ≥ 1` and `c₀ > 0`. -/
theorem bigL0_pos (c0 : ℝ) (hc0 : 0 < c0) (n : ℕ) (hn : 1 ≤ n) : 0 < bigL0 c0 n := by
  unfold bigL0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : (0 : ℝ) < (n : ℝ) ^ (-(7 : ℝ) / 8) := Real.rpow_pos_of_pos hn' _
  positivity

/-- `N^{1/4} = (2^{1/4})^n`. -/
theorem pow_quarter (n : ℕ) :
    ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 4) = ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

/-- **The level regime occurs**: for every `c₀ > 0`, from some `n` on, `ε = 1/4` (`L = n + 2`) is in
the range of the target and has `L ≤ L₀`. -/
theorem level_regime (c0 : ℝ) (hc0 : 0 < c0) :
    ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → bigL n (1 / 4) ≤ 2 ^ n ∧ bigL n (1 / 4) ≤ bigL0 c0 n := by
  have hr1 : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 4) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 hr1
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 / ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ n < c0 / 3 :=
    ht (Iio_mem_nhds (by positivity))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hev
  refine ⟨max n₁ 2, fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  refine ⟨(theorem4_range n hn2).2.2.2, ?_⟩
  have h := hn₁ n hn1
  have hrn : 0 < ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ n := pow_pos (by linarith) n
  have hnr : (n : ℝ) ^ 2 < c0 / 3 * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ n := by
    rwa [div_lt_iff₀ hrn] at h
  rw [bigL_quarter]
  unfold bigL0
  rw [pow_quarter]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < n := by linarith
  have hinv : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(7 : ℝ) / 8) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have key : (n : ℝ) + 2 ≤ c0 * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ n * (n : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hnpos]
    nlinarith
  calc (n : ℝ) + 2 ≤ c0 * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ n * (n : ℝ)⁻¹ := key
    _ ≤ c0 * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ n * (n : ℝ) ^ (-(7 : ℝ) / 8) :=
      mul_le_mul_of_nonneg_left hinv (mul_pos hc0 hrn).le

/-- `L = N` at `ε = 2^{n − N}`. -/
theorem bigL_smallest (n : ℕ) : bigL n ((2 : ℝ) ^ ((n : ℝ) - 2 ^ n)) = 2 ^ n := by
  unfold bigL
  rw [one_div, ← Real.rpow_neg (by norm_num), Real.logb_rpow (by norm_num) (by norm_num)]
  ring

/-- **The corrections-only regime occurs**: for every `c₀ > 0`, from some `n` on, the smallest `ε` of
the range (`ε = 2^{n − N}`, `L = N`) has `L > L₀`. -/
theorem corr_regime (c0 : ℝ) (hc0 : 0 < c0) :
    ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ bigL n ε = 2 ^ n ∧
      bigL0 c0 n < bigL n ε := by
  have hr1 : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 4) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 0 hr1
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 0 / ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ n < 1 / c0 :=
    ht (Iio_mem_nhds (by positivity))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hev
  refine ⟨max n₁ 2, fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  set ε : ℝ := (2 : ℝ) ^ ((n : ℝ) - 2 ^ n) with hε
  have hlt : ε < 1 / 2 := by
    rw [hε, show (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; norm_num,
      Real.rpow_lt_rpow_left_iff (by norm_num)]
    have := add_two_le_two_pow hn2
    linarith
  obtain ⟨h0, -, -⟩ := theorem4_range_small n ε le_rfl hlt
  refine ⟨ε, h0, hlt, bigL_smallest n, ?_⟩
  rw [bigL_smallest]
  have h := hn₁ n hn1
  set r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4) with hr
  have hrn : 0 < r ^ n := pow_pos (by linarith) n
  have hcr : c0 < r ^ n := by
    rw [pow_zero, div_lt_div_iff₀ hrn hc0, one_mul, one_mul] at h
    exact h
  have h4 : (2 : ℝ) ^ n = (r ^ n) ^ 4 := by
    rw [← pow_mul, mul_comm, pow_mul, hr, ← Real.rpow_natCast (2 ^ ((1 : ℝ) / 4)) 4,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  unfold bigL0
  rw [pow_quarter, ← hr]
  have hn' : (1 : ℝ) ≤ n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hle : (n : ℝ) ^ (-(7 : ℝ) / 8) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num)
  have hr1' : 1 ≤ r ^ n := one_le_pow₀ hr1.le
  calc c0 * r ^ n * (n : ℝ) ^ (-(7 : ℝ) / 8) ≤ c0 * r ^ n * 1 :=
        mul_le_mul_of_nonneg_left hle (mul_pos hc0 hrn).le
    _ < r ^ n * r ^ n * 1 := by
        rw [mul_one, mul_one]
        exact mul_lt_mul_of_pos_right hcr hrn
    _ ≤ (r ^ n) ^ 4 := by
        rw [mul_one, ← sq]
        have hx2 : 1 ≤ (r ^ n) ^ 2 := one_le_pow₀ hr1'
        calc (r ^ n) ^ 2 = (r ^ n) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (r ^ n) ^ 2 * (r ^ n) ^ 2 := mul_le_mul_of_nonneg_left hx2 (by positivity)
          _ = (r ^ n) ^ 4 := by ring
    _ = 2 ^ n := h4.symm

end

end QAlgLib.LIUUSYN.SanityPart3
