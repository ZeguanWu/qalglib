import QAlgLib.TANPROD.Statement
import QAlgLib.BOOLORCL.Main

/-!
# TANPROD: the count (proof)

Tan25 (arXiv:2509.25702v1) pp. 8–9: the lookup `U_g` has `r = m · 2L · 2^k` outputs on `n − k` bits and
costs `O(√(2^{n−k} r)) = O(2^{n/2} √(mL))`; the steps 3(a)–(d) cost `O(L 2^k)` for each `i`; in total
`O(2^{n/2} √(mL) + 2^k mL)`.

* `lookup_le`: the lookup of any `f : {0,1}^s → {0,1}^r`, `r ≥ 1`, with at most `c (√(r 2^s) + r)` T gates
  and ancillas. For `r ≤ 2^s` this is Lemma 2.3 as item `BOOLORCL` proves it (`BooleanOracleLe`). For
  `r > 2^s`, which that item leaves out of Lemma 2.3, the same cited proof with no low bits
  (`LookupSplit` at `k = 0`) gives `c (2^s + r) < 2cr`, which is within Tan's second term.
* `outputs_le`: `√(r 2^s) + r ≤ 2a · tanBound` for `L ≤ a log₂(2m/ε)` and `n = k + s`.
-/

namespace QAlgLib.TANPROD

open QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.BOOLORCL

/-- **The lookup for every `r ≥ 1`.** -/
theorem lookup_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ (s r : ℕ), 1 ≤ r → ∀ f : Qubits s → Qubits r,
    ∃ ℓ M : ℕ, (ℓ : ℝ) ≤ c * (Real.sqrt ((r : ℝ) * 2 ^ s) + r) ∧
      (M : ℝ) ≤ c * (Real.sqrt ((r : ℝ) * 2 ^ s) + r) ∧ HasExactImpl (boolOracle f) ℓ M := by
  obtain ⟨c₁, h₁⟩ := booleanOracleLe
  obtain ⟨c₂, h₂⟩ := lookupSplit
  refine ⟨|c₁| + 2 * |c₂|, by positivity, fun s r hr f => ?_⟩
  have hs : 0 ≤ Real.sqrt ((r : ℝ) * 2 ^ s) := Real.sqrt_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have a₁ := abs_nonneg c₁
  have a₂ := abs_nonneg c₂
  rcases le_or_gt r (2 ^ s) with h | h
  · obtain ⟨ℓ, M, hℓ, hM, hE⟩ := h₁ s r hr h f
    have key : c₁ * Real.sqrt ((r : ℝ) * 2 ^ s) ≤
        (|c₁| + 2 * |c₂|) * (Real.sqrt ((r : ℝ) * 2 ^ s) + r) := by
      have e1 := mul_le_mul_of_nonneg_right (le_abs_self c₁) hs
      have e2 := mul_nonneg a₁ hr0
      have e3 := mul_nonneg a₂ (add_nonneg hs hr0)
      linarith
    exact ⟨ℓ, M, hℓ.trans key, hM.trans key, hE⟩
  · obtain ⟨ℓ, M, hℓ, hM, hE⟩ := h₂ s r 0 (Nat.zero_le s) hr f
    have hle : (2 : ℝ) ^ s ≤ r := by exact_mod_cast h.le
    have key : c₂ * (2 ^ (s - 0) + (r : ℝ) * 2 ^ 0) ≤
        (|c₁| + 2 * |c₂|) * (Real.sqrt ((r : ℝ) * 2 ^ s) + r) := by
      rw [Nat.sub_zero, pow_zero, mul_one]
      have e0 : (0 : ℝ) ≤ 2 ^ s + r := by positivity
      have e1 := mul_le_mul_of_nonneg_right (le_abs_self c₂) e0
      have e2 := mul_le_mul_of_nonneg_left hle a₂
      have e3 := mul_nonneg a₁ (add_nonneg hs hr0)
      have e4 := mul_nonneg a₂ hs
      linarith
    exact ⟨ℓ, M, hℓ.trans key, hM.trans key, hE⟩

/-- **`√(r 2^s) + r` is within Tan's bound**, for `r = m · 2L · 2^k` outputs and `n = k + s`. -/
theorem outputs_le {m k s L r : ℕ} {a ε : ℝ} (ha : 1 ≤ a)
    (hl : 0 ≤ Real.logb 2 (2 * m / ε)) (hL : (L : ℝ) ≤ a * Real.logb 2 (2 * m / ε))
    (hr : r = m * (L * 2 * 2 ^ k)) :
    Real.sqrt ((r : ℝ) * 2 ^ s) + r ≤ 2 * a * tanBound (k + s) m k ε := by
  set l := Real.logb 2 (2 * m / ε) with hldef
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hrR : (r : ℝ) = m * (L * 2 * 2 ^ k) := by rw [hr]; push_cast; ring
  have hmL : (m : ℝ) * L ≤ m * (a * l) := mul_le_mul_of_nonneg_left hL hm0
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  -- the second term
  have e2 : (r : ℝ) ≤ 2 * a * (2 ^ k * m * l) := by
    rw [hrR]
    nlinarith [mul_le_mul_of_nonneg_left hmL h2k.le]
  -- the first term
  have hroot : (2 : ℝ) ^ (((k + s : ℕ) : ℝ) / 2) = Real.sqrt (2 ^ (k + s)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast 2 (k + s), ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hml : 0 ≤ (m : ℝ) * l := mul_nonneg hm0 hl
  have e1 : Real.sqrt ((r : ℝ) * 2 ^ s) ≤
      2 * a * (2 ^ (((k + s : ℕ) : ℝ) / 2) * Real.sqrt (m * l)) := by
    rw [hroot, ← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * a),
      ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hP : (0 : ℝ) < 2 ^ (k + s) := by positivity
    have h1 : (r : ℝ) * 2 ^ s = 2 * 2 ^ (k + s) * (m * L) := by rw [hrR, pow_add]; ring
    have h2 : 2 * 2 ^ (k + s) * ((m : ℝ) * L) ≤ 2 * 2 ^ (k + s) * (m * (a * l)) :=
      mul_le_mul_of_nonneg_left hmL (by positivity)
    have h3 : 2 * a ≤ (2 * a) ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hP.le hml)
    rw [h1]
    nlinarith
  rw [tanBound, ← hldef]
  linarith

end QAlgLib.TANPROD
