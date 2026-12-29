import QAlgLib.TANUSYN.Factors
import QAlgLib.TANUCU.Main

/-!
# TANUSYN: Tan's Theorem 1.1

Tan25 (arXiv:2509.25702v1), §4.2, p. 11, from Eqs. (8) and (9) (`Factors.lean`). Write `L = 2^a`, so
`a = log₂ L`.

* **Part 2** (`Eq89.tradeOff`). If `3k ≤ n − a`, then `4^k L ≤ 2^{(n+k)/2} √L` (the paper's Eq. (10)), so
  the first term dominates in Eqs. (8) and (9).
* **Part 1** (`Eq89.mainBound`).
  * `a ≤ n − 3`: the paper's choice `k = ⌊(n − a)/3⌋`, which is at least 1.
  * `a > n − 3`: `k = 1`. Then `2^{(n+1)/2} √L ≤ 4L`, so the expression in Eq. (8) is at most `8L`. The
    paper takes `k = 1` for `L ≥ 2^n`. For `2^{n−3} < L < 2^n` its `k = ⌊(n − a)/3⌋` is `0`, which is not
    allowed, so `k = 1` is taken there too (`items/TANUSYN/ITEM.md`, R7).
-/

namespace QAlgLib.TANUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

/-! ## Powers of two -/

lemma sqrt_two_rpow (a : ℝ) : Real.sqrt ((2 : ℝ) ^ a) = 2 ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- The expression in Eq. (8) for `L = 2^a`. -/
lemma eq8_two_rpow (n k : ℕ) (a : ℝ) :
    eq8 n k (2 ^ a) = (2 : ℝ) ^ (((n : ℝ) + k) / 2 + a / 2) + (2 : ℝ) ^ (2 * (k : ℝ) + a) := by
  have h4 : (4 : ℝ) ^ k = 2 ^ (2 * (k : ℝ)) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    norm_num
  rw [eq8, sqrt_two_rpow, h4, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]

/-- `L = 2^{log₂ L}`. -/
lemma bigL_eq {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 2) :
    bigL n ε = (2 : ℝ) ^ Real.logb 2 (bigL n ε) :=
  (Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans (one_lt_bigL hn hε hε2))).symm

/-- **Eq. (10)**: for `3k ≤ n − log₂ L` the first term dominates. -/
lemma eq8_le_of_le {n k : ℕ} {a : ℝ} (h : (k : ℝ) ≤ (n - a) / 3) :
    eq8 n k (2 ^ a) ≤ 2 * (2 ^ (((n : ℝ) + k) / 2) * Real.sqrt (2 ^ a)) := by
  have h1 : (2 : ℝ) ^ (2 * (k : ℝ) + a) ≤ 2 ^ (((n : ℝ) + k) / 2 + a / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [eq8_two_rpow, sqrt_two_rpow, ← Real.rpow_add (by norm_num)]
  linarith

/-- The case `k = 1` and `log₂ L > n − 3`: the expression in Eq. (8) is at most `8L`. -/
lemma eq8_one_le {n : ℕ} {a : ℝ} (h : (n : ℝ) - 3 < a) : eq8 n 1 (2 ^ a) ≤ 8 * 2 ^ a := by
  have e : (2 : ℝ) ^ (2 + a) = 4 * 2 ^ a := by
    rw [Real.rpow_add (by norm_num)]
    norm_num
  have h1 : (2 : ℝ) ^ (((n : ℝ) + 1) / 2 + a / 2) ≤ 2 ^ (2 + a) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [eq8_two_rpow, Nat.cast_one, mul_one]
  linarith

/-! ## Theorem 1.1 from Eqs. (8) and (9) -/

/-- **Eqs. (8) and (9)** for `1 ≤ k < n`. -/
lemma Eq89.apply {D : ℝ} (h : Eq89 D) {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < 2) {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) :
    ∃ ℓ m : ℕ, EpsApprox U ε ℓ m ∧
      (ℓ : ℝ) ≤ D * ((2 : ℝ) ^ ((n : ℝ) - k) * eq8 n k (bigL n ε)) ∧
      (m : ℝ) ≤ D * eq8 n k (bigL n ε) := by
  obtain ⟨c, rfl⟩ : ∃ c, n = c + k := ⟨n - k, by omega⟩
  have e : (2 : ℝ) ^ (((c + k : ℕ) : ℝ) - k) = 2 ^ c := by
    rw [Nat.cast_add, add_sub_cancel_right, Real.rpow_natCast]
  rw [e]
  exact h c k (by omega) hk ε hε hε2 U hU

/-- **The second part of Theorem 1.1**, from Eqs. (8) and (9). -/
lemma Eq89.tradeOff {D : ℝ} (hD : 0 ≤ D) (h : Eq89 D) {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < 2) {k : ℕ} (hk : 1 ≤ k) (hkL : (k : ℝ) ≤ ((n : ℝ) - Real.logb 2 (bigL n ε)) / 3)
    {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) :
    ∃ ℓ m : ℕ, EpsApprox U ε ℓ m ∧
      (ℓ : ℝ) ≤ 2 * D * ((2 : ℝ) ^ ((3 * (n : ℝ) - k) / 2) * Real.sqrt (bigL n ε)) ∧
      (m : ℝ) ≤ 2 * D * ((2 : ℝ) ^ (((n : ℝ) + k) / 2) * Real.sqrt (bigL n ε)) := by
  have hkn : k < n := by
    have := tradeOff_lt hn hε hε2 hkL
    omega
  obtain ⟨ℓ, m, hA, hℓ, hm⟩ := h.apply hk hkn hε hε2 hU
  have h1 := eq8_le_of_le hkL
  rw [← bigL_eq hn hε hε2] at h1
  have e : (2 : ℝ) ^ ((3 * (n : ℝ) - k) / 2) = 2 ^ ((n : ℝ) - k) * 2 ^ (((n : ℝ) + k) / 2) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  refine ⟨ℓ, m, hA, hℓ.trans ?_, hm.trans ?_⟩
  · calc D * ((2 : ℝ) ^ ((n : ℝ) - k) * eq8 n k (bigL n ε))
        ≤ D * ((2 : ℝ) ^ ((n : ℝ) - k) *
            (2 * (2 ^ (((n : ℝ) + k) / 2) * Real.sqrt (bigL n ε)))) := by gcongr
      _ = _ := by
        rw [e]
        ring
  · calc D * eq8 n k (bigL n ε)
        ≤ D * (2 * (2 ^ (((n : ℝ) + k) / 2) * Real.sqrt (bigL n ε))) := by gcongr
      _ = _ := by ring

/-- **The first part of Theorem 1.1**, from Eqs. (8) and (9). -/
lemma Eq89.mainBound {D : ℝ} (hD : 0 ≤ D) (h : Eq89 D) {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < 2) {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) :
    ∃ ℓ m : ℕ, EpsApprox U ε ℓ m ∧
      (ℓ : ℝ) ≤ 8 * D * ((2 : ℝ) ^ (4 * (n : ℝ) / 3) * bigL n ε ^ ((2 : ℝ) / 3) +
        2 ^ n * bigL n ε) ∧
      (m : ℝ) ≤ 8 * D * ((2 : ℝ) ^ (2 * (n : ℝ) / 3) * bigL n ε ^ ((1 : ℝ) / 3) + bigL n ε) := by
  have hL := bigL_eq hn hε hε2
  generalize ha : Real.logb 2 (bigL n ε) = a at hL
  have hT0 : 0 ≤ D * ((2 : ℝ) ^ (4 * (n : ℝ) / 3) * ((2 : ℝ) ^ a) ^ ((2 : ℝ) / 3)) := by positivity
  have hT1 : 0 ≤ D * ((2 : ℝ) ^ n * 2 ^ a) := by positivity
  have hM0 : 0 ≤ D * ((2 : ℝ) ^ (2 * (n : ℝ) / 3) * ((2 : ℝ) ^ a) ^ ((1 : ℝ) / 3)) := by positivity
  have hM1 : 0 ≤ D * (2 : ℝ) ^ a := by positivity
  rcases le_or_gt a (n - 3) with hc | hc
  · -- `L ≤ 2^{n−3}`: the paper's `k = ⌊(n − log₂ L)/3⌋`
    have hk : 1 ≤ ⌊((n : ℝ) - a) / 3⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hk1 : (⌊((n : ℝ) - a) / 3⌋₊ : ℝ) ≤ (n - a) / 3 := Nat.floor_le (by linarith)
    have hk2 := Nat.lt_floor_add_one (((n : ℝ) - a) / 3)
    obtain ⟨ℓ, m, hA, hℓ, hm⟩ := h.tradeOff hD hn hε hε2 hk (by rw [ha]; exact hk1) hU
    generalize ⌊((n : ℝ) - a) / 3⌋₊ = k at *
    rw [hL, sqrt_two_rpow, ← Real.rpow_add (by norm_num)] at hℓ hm
    have e1 : (2 : ℝ) ^ (4 * (n : ℝ) / 3) * ((2 : ℝ) ^ a) ^ ((2 : ℝ) / 3) * 2 =
        2 ^ (4 * (n : ℝ) / 3 + a * (2 / 3) + 1) := by
      rw [← Real.rpow_mul (by norm_num), Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
        Real.rpow_one]
    have e2 : (2 : ℝ) ^ (2 * (n : ℝ) / 3) * ((2 : ℝ) ^ a) ^ ((1 : ℝ) / 3) =
        2 ^ (2 * (n : ℝ) / 3 + a * (1 / 3)) := by
      rw [← Real.rpow_mul (by norm_num), Real.rpow_add (by norm_num)]
    have h1 : (2 : ℝ) ^ ((3 * (n : ℝ) - k) / 2 + a / 2) ≤
        2 ^ (4 * (n : ℝ) / 3 + a * (2 / 3) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (((n : ℝ) + k) / 2 + a / 2) ≤ 2 ^ (2 * (n : ℝ) / 3 + a * (1 / 3)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [← e1] at h1
    rw [← e2] at h2
    have h1' := mul_le_mul_of_nonneg_left h1 hD
    have h2' := mul_le_mul_of_nonneg_left h2 hD
    rw [hL]
    exact ⟨ℓ, m, hA, by linarith, by linarith⟩
  · -- `L > 2^{n−3}`: `k = 1`
    obtain ⟨ℓ, m, hA, hℓ, hm⟩ := h.apply le_rfl (by omega) hε hε2 hU
    have h1 := eq8_one_le hc
    rw [hL] at hℓ hm ⊢
    have e : (2 : ℝ) ^ ((n : ℝ) - (1 : ℕ)) * 2 = 2 ^ n := by
      rw [Nat.cast_one, ← Real.rpow_add_one (by norm_num), sub_add_cancel, Real.rpow_natCast]
    have h2 : D * ((2 : ℝ) ^ ((n : ℝ) - (1 : ℕ)) * eq8 n 1 (2 ^ a)) ≤
        4 * (D * ((2 : ℝ) ^ n * 2 ^ a)) := by
      calc D * ((2 : ℝ) ^ ((n : ℝ) - (1 : ℕ)) * eq8 n 1 (2 ^ a))
          ≤ D * ((2 : ℝ) ^ ((n : ℝ) - (1 : ℕ)) * (8 * 2 ^ a)) := by gcongr
        _ = _ := by
          rw [← e]
          ring
    have h3 := mul_le_mul_of_nonneg_left h1 hD
    exact ⟨ℓ, m, hA, by linarith, by linarith⟩

/-! ## The main theorem -/

/-- **Tan25 Theorem 1.1** (both parts), from Lemma 4.3. -/
theorem tanTheorem11 (H : TANUCU.TanLemma43) : MainBound ∧ TradeOff := by
  obtain ⟨D, hD, h⟩ := exists_eq89 H
  exact ⟨⟨8 * D, fun n hn ε hε hε2 U hU => h.mainBound hD hn hε hε2 hU⟩,
    ⟨2 * D, fun n hn ε hε hε2 k hk hkL U hU => h.tradeOff hD hn hε hε2 hk hkL hU⟩⟩

/-- **The statement of item `TANUSYN`**: Tan25 Theorem 1.1. The flagged hypothesis (Tan's Lemma 2.4) is
used only through Lemma 4.3 (item `TANUCU`). -/
theorem statement (hCT : FLAGGED.SingleQubitCliffordTApprox) : Statement :=
  tanTheorem11 (TANUCU.statement hCT)

end

end QAlgLib.TANUSYN
