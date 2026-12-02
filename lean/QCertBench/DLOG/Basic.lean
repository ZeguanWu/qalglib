import QCertBench.DLOG.State

/-!
# DLOG: phases, `{z}_q`, and `T` in closed form

* `ephase_mul`, `ephase_add_int`, `norm_ephase`, `ephase_eq`: `e^{2πiz/q}` is a character of `ℝ`
  of period `q`, of norm one;
* `braceq_add_int`, `braceq_of_mem`, `braceq_eq`: `{z}_q` depends on `z mod q` only and is `z` on
  `(−q/2, q/2]`; `{c(p−1)}_q = c(p−1) − qc'`;
* `floor_nat_div`: `⌊n/d⌋` over the reals is the natural quotient;
* `tVal_eq`: `T = d + rqc'/(p−1)`.
-/

namespace QCertBench.DLOG

open Complex Finset

noncomputable section

/-! ## The phase `e^{2πiz/q}` -/

lemma ephase_eq (q : ℕ) (z : ℝ) :
    ephase q z = cexp (((2 * Real.pi * z / q : ℝ) : ℂ) * I) := by
  rw [ephase]
  congr 1
  push_cast
  ring

lemma ephase_mul (q : ℕ) (z w : ℝ) : ephase q z * ephase q w = ephase q (z + w) := by
  rw [ephase, ephase, ephase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_ephase (q : ℕ) (z : ℝ) : ‖ephase q z‖ = 1 := by
  rw [ephase_eq, Complex.norm_exp_ofReal_mul_I]

lemma ephase_add_int (q : ℕ) (hq : q ≠ 0) (z : ℝ) (n : ℤ) :
    ephase q (z + q * n) = ephase q z := by
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq
  rw [ephase, ephase, ← mul_one (cexp (2 * Real.pi * I * z / q)),
    ← Complex.exp_int_mul_two_pi_mul_I n, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

/-! ## `{z}_q` -/

lemma braceq_add_int (q : ℝ) (hq : q ≠ 0) (z : ℝ) (n : ℤ) :
    braceq q (z + q * n) = braceq q z := by
  rw [braceq, braceq]
  have e : (z + q * n) / q - 1 / 2 = (z / q - 1 / 2) + n := by
    field_simp
    ring
  rw [e, Int.ceil_add_intCast]
  push_cast
  ring

lemma braceq_of_mem (q z : ℝ) (hq : 0 < q) (h1 : -(q / 2) < z) (h2 : z ≤ q / 2) :
    braceq q z = z := by
  rw [braceq]
  have h0 : ⌈z / q - 1 / 2⌉ = 0 := by
    rw [Int.ceil_eq_iff]
    have a1 : -(1 / 2) < z / q := by
      rw [lt_div_iff₀ hq]
      linarith
    have a2 : z / q ≤ 1 / 2 := by
      rw [div_le_iff₀ hq]
      linarith
    push_cast
    constructor <;> linarith
  rw [h0]
  simp

lemma eq_braceq_add (q z : ℝ) : z = braceq q z + q * ⌈z / q - 1 / 2⌉ := by
  rw [braceq]
  ring

/-- `{c(p−1)}_q = c(p−1) − qc'`. -/
lemma braceq_eq (p q c : ℕ) :
    braceq q ((c : ℝ) * ((p : ℝ) - 1)) = (c : ℝ) * ((p : ℝ) - 1) - q * cPrime p q c :=
  rfl

/-- `|{z}_q| ≤ 1/2` iff `z` is within `1/2` of a multiple of `q` (for `q > 1`). -/
lemma abs_braceq_le_half_iff (q z : ℝ) (hq : 1 < q) :
    |braceq q z| ≤ 1 / 2 ↔ ∃ n : ℤ, |z - q * n| ≤ 1 / 2 := by
  constructor
  · intro h
    refine ⟨⌈z / q - 1 / 2⌉, ?_⟩
    rwa [braceq] at h
  · rintro ⟨n, hn⟩
    have e : braceq q z = z - q * n := by
      have := braceq_add_int q (by linarith) (z - q * n) n
      rw [sub_add_cancel] at this
      rw [this]
      rw [abs_le] at hn
      exact braceq_of_mem q _ (by linarith) (by linarith) (by linarith)
    rw [e]
    exact hn

/-! ## Arithmetic -/

lemma floor_nat_div (n d : ℕ) (hd : 0 < d) : ⌊(n : ℝ) / d⌋ = ((n / d : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have e : (n : ℝ) = d * ((n / d : ℕ) : ℝ) + ((n % d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n d).symm
  have hm : ((n % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt n hd
  have hm0 : (0 : ℝ) ≤ ((n % d : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Int.cast_natCast]
  constructor
  · rw [le_div_iff₀ hd']
    nlinarith
  · rw [div_lt_iff₀ hd']
    nlinarith

lemma setting_pm1 {p g x r m k : ℕ} (h : Setting p g x r m k) : (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) := by
  have := setting_three h
  rw [Nat.cast_sub (by omega)]
  simp

lemma setting_pm1_pos {p g x r m k : ℕ} (h : Setting p g x r m k) : (0 : ℝ) < (p : ℝ) - 1 := by
  have := setting_three h
  have : (3 : ℝ) ≤ p := by exact_mod_cast this
  linarith

lemma setting_q_pos {p g x r m k : ℕ} (h : Setting p g x r m k) : 0 < 2 ^ m := by positivity

lemma setting_p_lt_q {p g x r m k : ℕ} (h : Setting p g x r m k) : (p : ℝ) < ((2 ^ m : ℕ) : ℝ) := by
  exact_mod_cast h.2.2.2.2.1

/-- **(6.8) in closed form**: `T = d + rqc'/(p−1)`. -/
lemma tVal_eq (p q r c d : ℕ) (hp : (p : ℝ) - 1 ≠ 0) :
    tVal p q r c d = d + (r : ℝ) * q * cPrime p q c / ((p : ℝ) - 1) := by
  rw [tVal, braceq_eq]
  field_simp
  ring

end

end QCertBench.DLOG
