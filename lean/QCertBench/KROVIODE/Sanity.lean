import QCertBench.KROVIODE.Statement

/-!
# KROVIODE: sanity checks

Not part of the proof. They show that the hypotheses of each claim can hold together, in one instance: `N = 1`,
`A = 0`, `h = 1`, `m = p = 1` (so `T = 1`), `k = 4`, `δ = 1/2`, `ε = 1`, `x₀ = e₀` and `b = 0`. Then `x(t) = x₀` for
every `t`, `x_T ≠ 0`, `me²/(k+1)! = e²/120 ≤ 1`, and Eq. (5.45) reads `2e³ ≤ 120`.
-/

namespace QCertBench.KROVIODE.Sanity

open Matrix QCertBench.ODETAYLORLS QCertBench.KROVIODE
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

/-- The initial vector `e₀ ∈ ℂ¹`. -/
def x0 : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1

theorem norm_x0 : ‖x0‖ = 1 := by
  simp [x0]

/-- With `A = 0` and `b = 0`, the solution is constant: `x(t) = x₀`. -/
theorem odeSol_zero (t : ℝ) : odeSol (0 : Matrix (Fin 1) (Fin 1) ℂ) x0 0 t = x0 := by
  simp [odeSol]

theorem exp_three_lt : Real.exp 3 < 21 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [e]
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  have : Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := by gcongr
  linarith [show (2.7182818286 : ℝ) ^ 3 < 21 by norm_num]

theorem exp_two_lt : Real.exp 2 < 8 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [e]
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  have : Real.exp 1 ^ 2 < 2.7182818286 ^ 2 := by gcongr
  linarith [show (2.7182818286 : ℝ) ^ 2 < 8 by norm_num]

theorem norm_hA : ‖((1 : ℝ) : ℂ) • (0 : Matrix (Fin 1) (Fin 1) ℂ)‖ ≤ 1 := by
  simp

theorem fact_five : ((4 + 1)! : ℝ) = 120 := by
  norm_num [Nat.factorial]

/-- Eq. (5.45) holds in the instance: `(1 · e³/(1/2))(1 + 1 · 1 · e² · ‖0‖/‖x_T‖) ≤ 5! = 120`. -/
theorem condition_545 :
    ((1 : ℕ) : ℝ) * Real.exp 3 / (1 / 2) *
        (1 + ((1 : ℕ) : ℝ) * 1 * Real.exp 2 * ‖(0 : EuclideanSpace ℂ (Fin 1))‖ /
          ‖odeSol (0 : Matrix (Fin 1) (Fin 1) ℂ) x0 0 (((1 : ℕ) : ℝ) * 1)‖) ≤ ((4 + 1)! : ℝ) := by
  rw [fact_five]
  simp only [norm_zero, mul_zero, zero_div, add_zero, mul_one, Nat.cast_one, one_mul]
  have := exp_three_lt
  linarith

/-- **The hypotheses of `Lemma9` and `Lemma10` hold together.** -/
theorem lemma9_hypotheses :
    (0 : ℝ) ≤ 1 ∧ ‖((1 : ℝ) : ℂ) • (0 : Matrix (Fin 1) (Fin 1) ℂ)‖ ≤ 1 ∧
      ((1 : ℕ) : ℝ) * Real.exp 2 / ((4 + 1)! : ℝ) ≤ 1 := by
  refine ⟨zero_le_one, norm_hA, ?_⟩
  rw [fact_five, div_le_one (by norm_num)]
  have := exp_two_lt
  simp only [Nat.cast_one, one_mul]
  linarith

/-- **The hypotheses of `Theorem3`, `Theorem4`, `Theorem5` and `Theorem7Correct` hold together** (with
`δ = 1/2 ≤ e`, `k = 4 ≥ 1`, `m = p = 1`, `2δ ≤ ε = 1`), and those of `LinearSystem` (`k, p ≥ 1`). -/
theorem theorem_hypotheses :
    (0 : ℝ) ≤ 1 ∧ ‖((1 : ℝ) : ℂ) • (0 : Matrix (Fin 1) (Fin 1) ℂ)‖ ≤ 1 ∧ (0 : ℝ) < 1 / 2 ∧
      (1 / 2 : ℝ) ≤ Real.exp 1 ∧ (1 / 2 : ℝ) ≤ 1 / 2 ∧ 1 ≤ 4 ∧ 1 ≤ 1 ∧ 2 * (1 / 2 : ℝ) ≤ 1 ∧
      odeSol (0 : Matrix (Fin 1) (Fin 1) ℂ) x0 0 (((1 : ℕ) : ℝ) * 1) ≠ 0 ∧
      ((1 : ℕ) : ℝ) * Real.exp 3 / (1 / 2) *
          (1 + ((1 : ℕ) : ℝ) * 1 * Real.exp 2 * ‖(0 : EuclideanSpace ℂ (Fin 1))‖ /
            ‖odeSol (0 : Matrix (Fin 1) (Fin 1) ℂ) x0 0 (((1 : ℕ) : ℝ) * 1)‖) ≤ ((4 + 1)! : ℝ) := by
  refine ⟨zero_le_one, norm_hA, by norm_num, ?_, le_rfl, by norm_num, le_rfl, by norm_num, ?_,
    condition_545⟩
  · have := Real.add_one_le_exp 1
    linarith
  · rw [odeSol_zero]
    intro h
    have := norm_x0
    rw [h, norm_zero] at this
    exact zero_ne_one this

end

end QCertBench.KROVIODE.Sanity
