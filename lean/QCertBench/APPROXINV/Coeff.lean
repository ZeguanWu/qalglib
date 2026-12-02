import QCertBench.APPROXINV.Cheb

/-!
# APPROXINV: bounds on the brackets of (77)

`[j] = ∑_{i=j+1}^{b} binom(2b, b+i)/2^{2b}` is the probability of more than `b + j` heads in `2b` fair flips.
* `coeffCKS_le_half`: `[j] ≤ [0] ≤ 1/2` (the symmetry `binom(2b, b+i) = binom(2b, b−i)`); used for
  `GSLW` Lemma 40's bound `|g| ≤ 4J` (R8).
* `coeffCKS_le_exp`: **`CKS` (89)**, `[j] ≤ e^{−j²/b}`, which the source cites as "the Chernoff bound". It is
  proved here (rule 4) by the exponential moment: for `t ≥ 0`,
  `∑_{k>b+j} binom(2b, k) ≤ e^{−t(b+j+1)} (1 + e^t)^{2b} = e^{−t(b+j+1)} 2^{2b} e^{tb} cosh(t/2)^{2b}`, with
  `cosh s ≤ e^{s²/2}` and `t = 2(j+1)/b`, which gives `e^{−(j+1)²/b} ≤ e^{−j²/b}`.
-/

namespace QCertBench.APPROXINV

open Polynomial

noncomputable section

/-- `[j] ≤ [0]`. -/
theorem coeffCKS_le_coeffCKS_zero (b j : ℕ) : coeffCKS b j ≤ coeffCKS b 0 := by
  unfold coeffCKS
  gcongr ?_ / _
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intros
    positivity

/-- `[j] ≤ 1/2`. -/
theorem coeffCKS_le_half (b j : ℕ) : coeffCKS b j ≤ 1 / 2 := by
  have h := two_mul_coeffCKS_zero b
  have : 0 ≤ ((2 * b).choose b : ℝ) / 2 ^ (2 * b) := by positivity
  linarith [coeffCKS_le_coeffCKS_zero b j]

/-- `e^t + 1 = 2 e^{t/2} cosh(t/2)`. -/
theorem exp_add_one_eq (t : ℝ) : Real.exp t + 1 = 2 * Real.exp (t / 2) * Real.cosh (t / 2) := by
  rw [Real.cosh_eq]
  have e1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
  linear_combination -e1 - e2

/-- **`CKS` (89)**: for `b ≥ 1`, `[j] ≤ e^{−j²/b}`. -/
theorem coeffCKS_le_exp {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    coeffCKS b j ≤ Real.exp (-(j : ℝ) ^ 2 / b) := by
  rcases le_or_gt b j with hbj | hjb
  · rw [coeffCKS_eq_zero hbj]
    positivity
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  set t : ℝ := 2 * ((j : ℝ) + 1) / b with ht
  have ht0 : 0 ≤ t := by positivity
  set h : ℕ → ℝ := fun k => ((2 * b).choose k : ℝ) * Real.exp (t * k) with hh
  have hh0 : ∀ k, 0 ≤ h k := fun k => by positivity
  set E : ℝ := Real.exp (-(t * ((b : ℝ) + j + 1))) with hE
  -- each term of the bracket, against the exponential moment
  have hterm : ∀ r ∈ Finset.range (b - j),
      ((2 * b).choose (b + (j + 1 + r)) : ℝ) ≤ E * h (b + j + 1 + r) := by
    intro r _
    have e : E * h (b + j + 1 + r) =
        ((2 * b).choose (b + (j + 1 + r)) : ℝ) * Real.exp (t * r) := by
      simp only [hE, hh]
      rw [show b + j + 1 + r = b + (j + 1 + r) by ring, mul_left_comm, ← Real.exp_add]
      congr 2
      push_cast
      ring
    rw [e]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hsum : ∑ r ∈ Finset.range (b - j), ((2 * b).choose (b + (j + 1 + r)) : ℝ) ≤
      E * (Real.exp t + 1) ^ (2 * b) := by
    calc ∑ r ∈ Finset.range (b - j), ((2 * b).choose (b + (j + 1 + r)) : ℝ)
        ≤ ∑ r ∈ Finset.range (b - j), E * h (b + j + 1 + r) := Finset.sum_le_sum hterm
      _ = E * ∑ r ∈ Finset.range (b - j), h (b + j + 1 + r) := by rw [Finset.mul_sum]
      _ ≤ E * ∑ k ∈ Finset.range (2 * b + 1), h k := by
          gcongr
          rw [show 2 * b + 1 = (b + j + 1) + (b - j) by omega, Finset.sum_range_add]
          have : 0 ≤ ∑ k ∈ Finset.range (b + j + 1), h k := Finset.sum_nonneg fun k _ => hh0 k
          linarith
      _ = E * (Real.exp t + 1) ^ (2 * b) := by
          rw [add_pow]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [hh, one_pow, mul_one]
          rw [← Real.exp_nat_mul]
          ring_nf
  -- `cosh(t/2)^{2b} ≤ e^{bt²/4}`
  have hc : Real.cosh (t / 2) ^ (2 * b) ≤ Real.exp (b * t ^ 2 / 4) := by
    calc Real.cosh (t / 2) ^ (2 * b) ≤ Real.exp ((t / 2) ^ 2 / 2) ^ (2 * b) := by
          gcongr
          exact Real.cosh_le_exp_half_sq _
      _ = Real.exp (b * t ^ 2 / 4) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
  have hexp : -(t * ((b : ℝ) + j + 1)) + ((2 * b : ℕ) : ℝ) * (t / 2) + b * t ^ 2 / 4 =
      -((j : ℝ) + 1) ^ 2 / b := by
    rw [ht]
    push_cast
    field_simp
    ring
  have hfinal : E * (Real.exp t + 1) ^ (2 * b) ≤ 2 ^ (2 * b) * Real.exp (-(j : ℝ) ^ 2 / b) := by
    rw [exp_add_one_eq, mul_pow, mul_pow]
    calc E * (2 ^ (2 * b) * Real.exp (t / 2) ^ (2 * b) * Real.cosh (t / 2) ^ (2 * b))
        ≤ E * (2 ^ (2 * b) * Real.exp (t / 2) ^ (2 * b) * Real.exp (b * t ^ 2 / 4)) := by gcongr
      _ = 2 ^ (2 * b) * Real.exp (-((j : ℝ) + 1) ^ 2 / b) := by
          rw [← hexp, Real.exp_add, Real.exp_add, ← Real.exp_nat_mul]
          ring
      _ ≤ 2 ^ (2 * b) * Real.exp (-(j : ℝ) ^ 2 / b) := by
          gcongr
          nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  rw [coeffCKS_eq_range, div_le_iff₀ (by positivity)]
  linarith
