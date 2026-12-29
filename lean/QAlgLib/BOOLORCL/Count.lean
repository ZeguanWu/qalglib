import QAlgLib.BOOLORCL.Statement

/-!
# BOOLORCL: the choice of `k` (proof)

Arithmetic only. LKS18 App. C, Theorem 2's proof (p. 16): "we set `k` such that `2^k ≈ √(N/b)`". Here
`k = lowBits n r = ⌊log₄ ⌊2^n / r⌋⌋`, for `1 ≤ r ≤ 2^n`. With `s = √(r · 2^n)`:

* `two_pow_hi_le`: `2^{n−k} ≤ 2 s`, from `2^n < 4 r 4^k`;
* `mul_two_pow_lo_le`: `r 2^k ≤ s`, from `r 4^k ≤ 2^n` (this needs `r ≤ 2^n`);
* `split_le`: `2^{n−k} + r 2^k ≤ 3 s`.
-/

namespace QAlgLib.BOOLORCL

/-- **The number of low bits**, `k = ⌊log₄ ⌊2^n / r⌋⌋`. -/
def lowBits (n r : ℕ) : ℕ :=
  Nat.log 4 (2 ^ n / r)

lemma four_pow_eq (k : ℕ) : 4 ^ k = 2 ^ k * 2 ^ k := by
  rw [← mul_pow]
  norm_num

lemma two_mul_sqrt (a : ℝ) : 2 * Real.sqrt a = Real.sqrt (4 * a) := by
  rw [Real.sqrt_mul (by norm_num) a, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma lowBits_mul_le {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ 2 ^ n) : r * 4 ^ lowBits n r ≤ 2 ^ n := by
  have hq : 2 ^ n / r ≠ 0 := (Nat.div_pos hrn hr).ne'
  calc r * 4 ^ lowBits n r ≤ r * (2 ^ n / r) := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 4 hq)
    _ ≤ 2 ^ n := Nat.mul_div_le _ _

lemma lt_lowBits (n : ℕ) {r : ℕ} (hr : 1 ≤ r) : 2 ^ n < 4 * r * 4 ^ lowBits n r := by
  have h1 : 2 ^ n / r < 4 ^ (lowBits n r + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2 ^ n < 4 ^ (lowBits n r + 1) * r := (Nat.div_lt_iff_lt_mul hr).1 h1
  calc 2 ^ n < 4 ^ (lowBits n r + 1) * r := h2
    _ = 4 * r * 4 ^ lowBits n r := by rw [pow_succ]; ring

lemma lowBits_le {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ 2 ^ n) : lowBits n r ≤ n := by
  refine (Nat.pow_le_pow_iff_right (a := 2) (by norm_num)).1 ?_
  calc 2 ^ lowBits n r ≤ 4 ^ lowBits n r := Nat.pow_le_pow_left (by norm_num) _
    _ ≤ r * 4 ^ lowBits n r := Nat.le_mul_of_pos_left _ hr
    _ ≤ 2 ^ n := lowBits_mul_le hr hrn

/-- `2^h ≤ 2 √(r 2^n)` for `h = n − k`. -/
lemma two_pow_hi_le {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ 2 ^ n) :
    (2 : ℝ) ^ (n - lowBits n r) ≤ 2 * Real.sqrt ((r : ℝ) * 2 ^ n) := by
  set k := lowBits n r with hkdef
  have hsplit : 2 ^ (n - k) * 2 ^ k = 2 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel (lowBits_le hr hrn)]
  have hlt : 2 ^ n < 4 * r * (2 ^ k * 2 ^ k) := by
    rw [← four_pow_eq]
    exact lt_lowBits n hr
  have h1 : 2 ^ (n - k) < 4 * r * 2 ^ k := by
    refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ k) ?_
    rw [hsplit]
    calc 2 ^ n < 4 * r * (2 ^ k * 2 ^ k) := hlt
      _ = 4 * r * 2 ^ k * 2 ^ k := by ring
  have h2 : 2 ^ (n - k) * 2 ^ (n - k) ≤ 4 * (r * 2 ^ n) := by
    calc 2 ^ (n - k) * 2 ^ (n - k) ≤ 2 ^ (n - k) * (4 * r * 2 ^ k) :=
          Nat.mul_le_mul_left _ h1.le
      _ = 4 * (r * (2 ^ (n - k) * 2 ^ k)) := by ring
      _ = 4 * (r * 2 ^ n) := by rw [hsplit]
  have h3 : ((2 : ℝ) ^ (n - k)) * 2 ^ (n - k) ≤ 4 * ((r : ℝ) * 2 ^ n) := by exact_mod_cast h2
  rw [two_mul_sqrt]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq]
  exact h3

/-- `r 2^k ≤ √(r 2^n)`. -/
lemma mul_two_pow_lo_le {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ 2 ^ n) :
    (r : ℝ) * 2 ^ lowBits n r ≤ Real.sqrt ((r : ℝ) * 2 ^ n) := by
  have h := lowBits_mul_le hr hrn
  rw [four_pow_eq] at h
  have h1 : r * 2 ^ lowBits n r * (r * 2 ^ lowBits n r) ≤ r * 2 ^ n := by
    calc r * 2 ^ lowBits n r * (r * 2 ^ lowBits n r)
        = r * (r * (2 ^ lowBits n r * 2 ^ lowBits n r)) := by ring
      _ ≤ r * 2 ^ n := Nat.mul_le_mul_left _ h
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq]
  exact_mod_cast h1

lemma one_le_sqrt (n : ℕ) {r : ℕ} (hr : 1 ≤ r) : 1 ≤ Real.sqrt ((r : ℝ) * 2 ^ n) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h : 1 ≤ r * 2 ^ n := Nat.mul_pos hr (by positivity)
  rw [one_pow]
  exact_mod_cast h

/-- **The count for this `k`**: `2^{n−k} + r 2^k ≤ 3 √(r 2^n)`. -/
theorem split_le {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ 2 ^ n) :
    (2 : ℝ) ^ (n - lowBits n r) + (r : ℝ) * 2 ^ lowBits n r ≤ 3 * Real.sqrt ((r : ℝ) * 2 ^ n) := by
  have h1 := two_pow_hi_le hr hrn
  have h2 := mul_two_pow_lo_le hr hrn
  linarith

end QAlgLib.BOOLORCL
