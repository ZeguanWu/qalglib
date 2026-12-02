import QCertBench.PDEFDM.Statement

/-!
# PDEFDM: the coefficients `r_j` of the order-`2k` central difference

CLO20 (3.4), (3.8)–(3.11), (3.17)–(3.23):
* `(k!)² ≤ (k−j)!(k+j)!` (3.9), so `|r_j| ≤ 2/j²` (`eq38`);
* `∑_{j=1}^k r_j j² = 1` (`eq323`): `r_j j² = (2(k!)²/(2k)!)(−1)^{j+1} C(2k, k+j)`, and the alternating
  sum telescopes by Pascal's rule to `C(2k−1, k) = C(2k, k)/2`;
* `∑_{j=1}^k |r_j| ≤ π²/3` (`sum_abs_coeff_le`), from `∑ 1/j² ≤ π²/6`, and `|r_0| ≤ 2∑|r_j|`.
-/

namespace QCertBench.PDEFDM

open Finset

/-- A sum over `Icc 1 k` as a sum over `range k`. -/
theorem sum_Icc_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∑ j ∈ Icc 1 k, f j = ∑ j ∈ range k, f (j + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- CLO20 (3.9): `(k!)² ≤ (k−j)!(k+j)!`, written with `k = j + m`. -/
theorem factorial_sq_le (j m : ℕ) : (j + m).factorial ^ 2 ≤ m.factorial * (2 * j + m).factorial := by
  induction j with
  | zero => simp [sq]
  | succ j ih =>
    have h1 : (j + 1 + m).factorial = (j + m + 1) * (j + m).factorial := by
      rw [show j + 1 + m = (j + m) + 1 by ring, Nat.factorial_succ]
    have h2 : (2 * (j + 1) + m).factorial =
        (2 * j + m + 2) * ((2 * j + m + 1) * (2 * j + m).factorial) := by
      rw [show 2 * (j + 1) + m = (2 * j + m + 1) + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ]
    rw [h1, h2]
    have h3 : (j + m + 1) ^ 2 ≤ (2 * j + m + 2) * (2 * j + m + 1) := by nlinarith
    calc ((j + m + 1) * (j + m).factorial) ^ 2
        = (j + m + 1) ^ 2 * (j + m).factorial ^ 2 := by ring
      _ ≤ ((2 * j + m + 2) * (2 * j + m + 1)) * (m.factorial * (2 * j + m).factorial) :=
          Nat.mul_le_mul h3 ih
      _ = m.factorial * ((2 * j + m + 2) * ((2 * j + m + 1) * (2 * j + m).factorial)) := by ring

theorem factorial_sq_le' {k j : ℕ} (hjk : j ≤ k) :
    ((k.factorial : ℝ)) ^ 2 ≤ ((k - j).factorial : ℝ) * ((k + j).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = j + m := ⟨k - j, by omega⟩
  rw [show j + m - j = m by omega, show j + m + j = 2 * j + m by ring]
  exact_mod_cast factorial_sq_le j m

/-- **CLO20 (3.8).** -/
theorem eq38 : Eq38 := by
  intro k j hj hjk
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hf1 : (0 : ℝ) < ((k - j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hf2 : (0 : ℝ) < ((k + j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hden : (0 : ℝ) < (j : ℝ) ^ 2 * ((k - j).factorial : ℝ) * ((k + j).factorial : ℝ) := by
    positivity
  rw [coeff, abs_div, abs_of_pos hden]
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_two, Nat.abs_cast]
  rw [div_le_div_iff₀ hden (by positivity)]
  have := factorial_sq_le' hjk
  nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (j : ℝ) ^ 2)]

theorem abs_coeff_le {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) : |coeff k j| ≤ 2 / (j : ℝ) ^ 2 :=
  eq38 k j hj hjk

/-- `∑_{j=1}^k 1/j² ≤ π²/6`. -/
theorem sum_inv_sq_le (k : ℕ) : ∑ j ∈ Icc 1 k, 1 / (j : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 :=
  sum_le_hasSum _ (fun i _ => by positivity) hasSum_zeta_two

/-- CLO20 (3.10): `∑_{j=1}^k |r_j| ≤ π²/3`. -/
theorem sum_abs_coeff_le (k : ℕ) : ∑ j ∈ Icc 1 k, |coeff k j| ≤ Real.pi ^ 2 / 3 := by
  calc ∑ j ∈ Icc 1 k, |coeff k j| ≤ ∑ j ∈ Icc 1 k, 2 * (1 / (j : ℝ) ^ 2) := by
        refine sum_le_sum fun j hj => ?_
        rw [mem_Icc] at hj
        rw [mul_one_div]
        exact abs_coeff_le hj.1 hj.2
    _ = 2 * ∑ j ∈ Icc 1 k, 1 / (j : ℝ) ^ 2 := by rw [mul_sum]
    _ ≤ 2 * (Real.pi ^ 2 / 6) := by gcongr; exact sum_inv_sq_le k
    _ = Real.pi ^ 2 / 3 := by ring

/-- CLO20 (3.11): `|r_0| ≤ 2∑_{j=1}^k |r_j|`. -/
theorem abs_coeff0_le (k : ℕ) : |coeff0 k| ≤ 2 * ∑ j ∈ Icc 1 k, |coeff k j| := by
  rw [coeff0, abs_mul, abs_neg, abs_two]
  gcongr
  exact abs_sum_le_sum_abs _ _

/-- `r_j j² = (2(k!)²/(2k)!) (−1)^{j+1} C(2k, k+j)` for `1 ≤ j ≤ k`. -/
theorem coeff_mul_sq {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    coeff k j * (j : ℝ) ^ 2 =
      2 * (k.factorial : ℝ) ^ 2 / ((2 * k).factorial : ℝ) * ((-1) ^ (j + 1) *
        ((2 * k).choose (k + j) : ℝ)) := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hf1 : ((k - j).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf2 : ((k + j).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf3 : ((2 * k).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hch : ((2 * k).choose (k + j) : ℝ) =
      ((2 * k).factorial : ℝ) / (((k + j).factorial : ℝ) * ((k - j).factorial : ℝ)) := by
    rw [Nat.cast_choose ℝ (by omega : k + j ≤ 2 * k), show 2 * k - (k + j) = k - j by omega]
  rw [coeff, hch]
  field_simp

/-- The telescoping alternating sum: for `k = k' + 1` and `N ≤ k`,
`∑_{j=1}^N (−1)^{j+1} C(2k, k+j) = C(2k−1, k) + (−1)^{N+1} C(2k−1, k+N)`. -/
theorem alt_sum_choose (k' N : ℕ) :
    ∑ j ∈ range N, ((-1 : ℝ) ^ (j + 1 + 1) * ((2 * k' + 2).choose (k' + 1 + (j + 1)) : ℝ)) =
      ((2 * k' + 1).choose (k' + 1) : ℝ) + (-1) ^ (N + 1) * ((2 * k' + 1).choose (k' + 1 + N) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    have hp : ((2 * k' + 2).choose (k' + 1 + (N + 1)) : ℝ) =
        ((2 * k' + 1).choose (k' + 1 + N) : ℝ) + ((2 * k' + 1).choose (k' + 1 + (N + 1)) : ℝ) := by
      rw [show 2 * k' + 2 = (2 * k' + 1) + 1 by ring, show k' + 1 + (N + 1) = (k' + 1 + N) + 1 by ring,
        Nat.choose_succ_succ']
      push_cast; ring
    rw [hp]
    ring

/-- **CLO20 (3.17)–(3.23).** -/
theorem eq323 : Eq323 := by
  intro k hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [neg_inj, sum_Icc_one]
  have h1 : ∀ j ∈ range (k' + 1), coeff (k' + 1) (j + 1) * ((j + 1 : ℕ) : ℝ) ^ 2 =
      2 * ((k' + 1).factorial : ℝ) ^ 2 / ((2 * (k' + 1)).factorial : ℝ) *
        ((-1) ^ (j + 1 + 1) * ((2 * k' + 2).choose (k' + 1 + (j + 1)) : ℝ)) := by
    intro j hj
    rw [mem_range] at hj
    rw [coeff_mul_sq (by omega) (by omega), show 2 * (k' + 1) = 2 * k' + 2 by ring]
  rw [sum_congr rfl h1, ← mul_sum, alt_sum_choose]
  have h0 : (2 * k' + 1).choose (k' + 1 + (k' + 1)) = 0 :=
    Nat.choose_eq_zero_of_lt (by omega)
  rw [h0, Nat.cast_zero, mul_zero, add_zero]
  -- `C(2k−1, k) = C(2k, k)/2` and `C(2k, k) = (2k)!/(k!)²`
  have hsym : (2 * k' + 1).choose k' = (2 * k' + 1).choose (k' + 1) :=
    Nat.choose_symm_of_eq_add (by ring)
  have hc : ((2 * k' + 2).choose (k' + 1) : ℝ) = 2 * ((2 * k' + 1).choose (k' + 1) : ℝ) := by
    rw [show 2 * k' + 2 = (2 * k' + 1) + 1 by ring, Nat.choose_succ_succ', hsym]
    push_cast; ring
  have hcf : ((2 * k' + 2).choose (k' + 1) : ℝ) =
      ((2 * k' + 2).factorial : ℝ) / (((k' + 1).factorial : ℝ) * ((k' + 1).factorial : ℝ)) := by
    rw [Nat.cast_choose ℝ (by omega : k' + 1 ≤ 2 * k' + 2), show 2 * k' + 2 - (k' + 1) = k' + 1 by omega]
  have hf : ((k' + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf2 : ((2 * k' + 2).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have key : ((2 * k' + 1).choose (k' + 1) : ℝ) =
      ((2 * k' + 2).factorial : ℝ) / (2 * (((k' + 1).factorial : ℝ) * ((k' + 1).factorial : ℝ))) := by
    have h2 : ((2 * k' + 1).choose (k' + 1) : ℝ) = ((2 * k' + 2).choose (k' + 1) : ℝ) / 2 := by
      rw [hc]; ring
    rw [h2, hcf, div_div]
    congr 1
    ring
  rw [key, show 2 * (k' + 1) = 2 * k' + 2 by ring]
  field_simp

end QCertBench.PDEFDM
