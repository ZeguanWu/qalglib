import QCertBench.DLOG.Basic

/-!
# DLOG: (6.5)–(6.9)

For each `b` the condition `a − rb ≡ j (mod p − 1)` has the one solution
`a = (br + j) mod (p − 1) = br + j − (p − 1)⌊(br + j)/(p − 1)⌋` below `p − 1`, and the exponent
`ac + bd` differs from `jc + bT + V` by `q c' ⌊(br + j)/(p − 1)⌋`, a multiple of `q`.
-/

namespace QCertBench.DLOG

open Complex Finset

noncomputable section

theorem eq67 : Eq67 := by
  intro p g x r m k h c d j hc hd hj
  have hp3 := setting_three h
  have hpm1 := setting_pm1 h
  set P := p - 1 with hP
  have hP0 : 0 < P := by omega
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  set a0 := (b * r + j) % P with ha0
  have ha0lt : a0 < P := Nat.mod_lt _ hP0
  rw [Finset.sum_eq_single_of_mem a0 (Finset.mem_range.2 ha0lt)]
  · rw [if_pos]
    · rw [ephase_mul, ephase_mul, ← ephase_add_int (2 ^ m) (by positivity) ((a0 : ℝ) * c + b * d)
        ((((b * r + j) / P : ℕ) : ℤ) * cPrime p (2 ^ m) c)]
      congr 1
      simp only [tVal, vVal]
      rw [braceq_eq, hpm1, floor_nat_div _ _ hP0]
      have e : ((b * r + j : ℕ) : ℝ) = P * (((b * r + j) / P : ℕ) : ℝ) + (a0 : ℝ) := by
        rw [ha0]
        exact_mod_cast (Nat.div_add_mod _ _).symm
      generalize ((b * r + j) / P) = F at e ⊢
      push_cast at e ⊢
      have hPne : (P : ℝ) ≠ 0 := by exact_mod_cast hP0.ne'
      field_simp
      linear_combination (-(c : ℝ) * P) * e
    · rw [ha0, ZMod.natCast_mod]
      push_cast
      ring
  · intro a ha hne
    rw [if_neg]
    intro hcond
    apply hne
    have e : (a : ZMod P) = ((b * r + j : ℕ) : ZMod P) := by
      push_cast
      linear_combination hcond
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Finset.mem_range.1 ha)] at e
    rw [ha0, e]

end

end QCertBench.DLOG
