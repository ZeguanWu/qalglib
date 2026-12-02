import QCertBench.DLOG.Statement
import QCertBench.QFT.Basic

/-!
# DLOG: sanity checks

The hypotheses of `QCertBench.DLOG.Statement` hold together, and the definitions are what the
source describes, on the cases the brief names:
* `p = 5`, `g = 2` (order 4), `q = 8`, `k = 3`: the setting holds with `r = 0` (`x = 1`,
  `setting_5_r0`) and with `r = 3` (`x = 3`, `setting_5_r3`);
* `p = 7`, `g = 3` (order 6), `x = 2 = 3²`, `q = 8` (`setting_7`);
* `{z}_q` lies in `(−q/2, q/2]` (`braceq_mem`; `{4}_8 = {−4}_8 = 4`), `c = d = 0` is good for
  `r = 0` (`good_zero`), the label `lab n v` encodes `v mod 2^n` (`toNat_lab`), and `c'` is the
  integer of (6.19) (`cPrime_eq`).
-/

namespace QCertBench.DLOG

open Matrix QCertBench.CIRCUIT QCertBench.QFT Complex

noncomputable section

lemma orderOf_two_zmod5 : orderOf ((2 : ℕ) : ZMod 5) = 5 - 1 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro n hn h0
  interval_cases n <;> decide

lemma orderOf_three_zmod7 : orderOf ((3 : ℕ) : ZMod 7) = 7 - 1 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro n hn h0
  interval_cases n <;> decide

theorem setting_5_r0 : Setting 5 2 1 0 3 3 :=
  ⟨by norm_num, orderOf_two_zmod5, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩

theorem setting_5_r3 : Setting 5 2 3 3 3 3 :=
  ⟨by norm_num, orderOf_two_zmod5, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩

theorem setting_7 : Setting 7 3 2 2 3 3 :=
  ⟨by norm_num, orderOf_three_zmod7, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩

theorem braceq_mem (q z : ℝ) (hq : 0 < q) : -(q / 2) < braceq q z ∧ braceq q z ≤ q / 2 := by
  have h1 := Int.ceil_lt_add_one (z / q - 1 / 2)
  have h2 := Int.le_ceil (z / q - 1 / 2)
  rw [braceq]
  have e : z = q * (z / q) := by field_simp
  constructor
  · nlinarith
  · nlinarith

theorem braceq_examples : braceq 8 4 = 4 ∧ braceq 8 (-4) = 4 := by
  constructor
  · rw [braceq, show (4 : ℝ) / 8 - 1 / 2 = 0 by norm_num, Int.ceil_zero]
    norm_num
  · rw [braceq, show (-4 : ℝ) / 8 - 1 / 2 = -1 by norm_num,
      show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Int.ceil_intCast]
    norm_num

theorem good_zero : IsGood 5 (2 ^ 3) 0 0 0 := by
  have h : braceq 8 0 = 0 := by
    rw [braceq, show (0 : ℝ) / 8 - 1 / 2 = -(1 / 2) by norm_num]
    have : ⌈(-(1 / 2) : ℝ)⌉ = 0 := by
      rw [Int.ceil_eq_iff]
      norm_num
    rw [this]
    norm_num
  refine ⟨?_, ?_⟩ <;> norm_num [tVal, h]

theorem toNat_lab (n v : ℕ) : toNat (lab n v) = v % 2 ^ n := by
  rw [← labelEquiv_apply, lab, Equiv.apply_symm_apply]

theorem cPrime_eq (p q c : ℕ) (hq : 0 < q) :
    ((c : ℝ) * ((p : ℝ) - 1) - braceq q ((c : ℝ) * ((p : ℝ) - 1))) / q = cPrime p q c := by
  rw [braceq, cPrime]
  field_simp
  ring

end

end QCertBench.DLOG
