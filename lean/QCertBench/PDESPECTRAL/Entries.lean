import QCertBench.PDESPECTRAL.Statement

/-!
# PDESPECTRAL: the entries of `D̄^{(2)}_n` for non-periodic conditions (4.60)

`[D_n²]_{kr} = ∑_l [D_n]_{kl}[D_n]_{lr}`. A term is nonzero only for `k < l < r` with `k + l` and
`l + r` odd, so `k + r` is even. Then `σ_l = 1`, and the sum is `(2r/σ_k) ∑ 2l` over
`l = k + 1, k + 3, …, r − 1`, which is `(2r/σ_k)(r² − k²)/2` (the arithmetic sum of (4.60), by
induction on `(r − k)/2`). Rows `n − 1` and `n` of `D_n²` are zero, and `G_n` supplies them.
-/

namespace QCertBench.PDESPECTRAL

open Matrix Finset

noncomputable section

/-- `∑_{l < k + 2j, k < l, k + l odd} 2l = 2j(k + j)`. -/
lemma sum_odd_step (k j : ℕ) :
    ∑ l ∈ range (k + 2 * j), (if k < l ∧ (k + l) % 2 = 1 then (2 * l : ℝ) else 0) =
      2 * j * (k + j) := by
  induction j with
  | zero =>
    simp only [mul_zero, add_zero, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [ite_eq_right (by omega)]
  | succ j ih =>
    rw [show k + 2 * (j + 1) = k + 2 * j + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, ite_eq_right (by omega), ite_eq_left (by omega)]
    push_cast
    ring

/-- The sum behind (4.60): over `l < r`, `∑_{k < l, k + l odd, l + r odd} 2l` is `(r² − k²)/2` if
`k + r` is even and `r > k + 1`, and `0` otherwise. -/
lemma sum_mid (k r : ℕ) :
    ∑ l ∈ range r, (if k < l ∧ (k + l) % 2 = 1 ∧ (l + r) % 2 = 1 then (2 * l : ℝ) else 0) =
      if k + 1 < r ∧ (k + r) % 2 = 0 then (((r : ℝ) ^ 2 - (k : ℝ) ^ 2) / 2) else 0 := by
  by_cases hp : (k + r) % 2 = 0
  · -- the parity conditions agree
    have hc : ∀ l, (k < l ∧ (k + l) % 2 = 1 ∧ (l + r) % 2 = 1) ↔ (k < l ∧ (k + l) % 2 = 1) := by
      intro l; omega
    simp_rw [hc]
    by_cases hkr : k < r
    · obtain ⟨j, rfl⟩ : ∃ j, r = k + 2 * j := ⟨(r - k) / 2, by omega⟩
      rw [sum_odd_step]
      by_cases hj : j = 0
      · subst hj
        simp
      · rw [ite_eq_left ⟨by omega, hp⟩]
        push_cast
        ring
    · rw [ite_eq_right (by omega)]
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_range] at hl
      rw [ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [ite_eq_right (by omega)]

/-- The entries of `D_n²` for the Chebyshev `D_n` (4.48). -/
lemma chebD_sq_apply (n : ℕ) (k r : Fin (n + 1)) :
    (chebD n ^ 2) k r =
      if (k : ℕ) + 1 < r ∧ Even ((k : ℕ) + r) then
        (((r : ℕ) * (((r : ℕ) : ℝ) ^ 2 - ((k : ℕ) : ℝ) ^ 2) / sigmaC k : ℝ) : ℂ)
      else 0 := by
  rw [sq, mul_apply]
  -- each term of the product
  have hterm : ∀ l : Fin (n + 1), chebD n k l * chebD n l r =
      (((2 * (r : ℕ) / sigmaC k) *
        (if (k : ℕ) < l ∧ (l : ℕ) < r ∧ ((k : ℕ) + l) % 2 = 1 ∧ ((l : ℕ) + r) % 2 = 1
          then (2 * (l : ℕ) : ℝ) else 0) : ℝ) : ℂ) := by
    intro l
    simp only [chebD, of_apply, Nat.odd_iff]
    by_cases h : (k : ℕ) < l ∧ (l : ℕ) < r ∧ ((k : ℕ) + l) % 2 = 1 ∧ ((l : ℕ) + r) % 2 = 1
    · have hl : sigmaC (l : ℕ) = 1 := by rw [sigmaC, ite_eq_right (by omega)]
      rw [ite_eq_left ⟨h.1, h.2.2.1⟩, ite_eq_left ⟨h.2.1, h.2.2.2⟩, ite_eq_left h, hl]
      push_cast
      ring
    · rw [ite_eq_right h, mul_zero, Complex.ofReal_zero]
      by_cases h1 : (k : ℕ) < l ∧ ((k : ℕ) + l) % 2 = 1
      · rw [ite_eq_left h1, ite_eq_right (fun h2 => h ⟨h1.1, h2.1, h1.2, h2.2⟩), mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  simp_rw [hterm]
  rw [← Complex.ofReal_sum, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range
    (fun l => if (k : ℕ) < l ∧ l < (r : ℕ) ∧ ((k : ℕ) + l) % 2 = 1 ∧ (l + (r : ℕ)) % 2 = 1
      then (2 * l : ℝ) else 0) (n + 1)]
  -- terms with `l ≥ r` vanish, and below `r` the condition `l < r` holds
  have hr : (r : ℕ) ≤ n + 1 := r.isLt.le
  have hsub : ∑ l ∈ range (n + 1),
      (if (k : ℕ) < l ∧ l < (r : ℕ) ∧ ((k : ℕ) + l) % 2 = 1 ∧ (l + (r : ℕ)) % 2 = 1
        then (2 * l : ℝ) else 0) =
      ∑ l ∈ range (r : ℕ), (if (k : ℕ) < l ∧ ((k : ℕ) + l) % 2 = 1 ∧ (l + (r : ℕ)) % 2 = 1
        then (2 * l : ℝ) else 0) := by
    rw [← Finset.sum_subset (Finset.range_mono hr) (fun l _ hl' => by
      rw [Finset.mem_range] at hl'
      rw [ite_eq_right (by omega)])]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    by_cases h : (k : ℕ) < l ∧ ((k : ℕ) + l) % 2 = 1 ∧ (l + (r : ℕ)) % 2 = 1
    · rw [ite_eq_left ⟨h.1, hl, h.2⟩, ite_eq_left h]
    · rw [ite_eq_right (by tauto), ite_eq_right h]
  rw [hsub, sum_mid]
  simp only [Nat.even_iff]
  split_ifs with h
  · push_cast
    ring
  · simp

theorem eq460 : Eq460 := by
  intro n k r
  have hr := r.isLt
  rw [dbarCheb, Matrix.add_apply, chebD_sq_apply]
  simp only [chebG, of_apply]
  by_cases h1 : (k : ℕ) = n
  · simp only [ite_eq_left h1]
    rw [ite_eq_right (by omega), zero_add]
  · simp only [ite_eq_right h1]
    by_cases h2 : (k : ℕ) + 1 = n
    · simp only [ite_eq_left h2]
      rw [ite_eq_right (by omega), zero_add]
    · simp only [ite_eq_right h2, add_zero]

end

end QCertBench.PDESPECTRAL
