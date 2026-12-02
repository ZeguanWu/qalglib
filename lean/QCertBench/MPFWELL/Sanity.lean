import QCertBench.MPFWELL.Statement

/-!
# MPFWELL: non-vacuity and definition checks

* `Eq5`'s hypotheses hold for `k_j = j` (`eq5_hyps`); `Eq10`'s scale condition for `K = √8m/π`.
  The other claims have no hypotheses beyond `m ≥ 1` or `m ≥ 2`.
* The definitions at small orders: for `m = 1`, the point `x₁ = sin²(π/4) = 1/2`, `a₁ = cot(π/4) = 1`,
  and the single condition `∑ a_j = 1` (`chebNode_one`, `chebCoeff_one`, `orderConditions_one`).
* `symmetricU2` for two terms is `e^{−ih₀Δ/2} e^{−ih₁Δ/2} e^{−ih₁Δ/2} e^{−ih₀Δ/2}` (`symmetricU2_two`),
  the symmetric product of (1); `multiproduct` with one term `a = 1`, `k = 1` is the base formula
  (`multiproduct_single`).
-/

namespace QCertBench.MPFWELL

open Real Finset

/-- `Eq5`'s hypotheses hold: `k_j = j` (LKW19's `j ∈ [m]`). -/
theorem eq5_hyps (m : ℕ) :
    (∀ j : Fin m, 0 < ((j : ℕ) + 1 : ℝ)) ∧ Function.Injective fun j : Fin m => ((j : ℕ) + 1 : ℝ) := by
  refine ⟨fun j => by positivity, fun i j h => ?_⟩
  have : ((i : ℕ) : ℝ) = (j : ℕ) := by simpa using h
  exact Fin.ext (by exact_mod_cast this)

/-- `Eq10`'s scale condition can hold. -/
theorem eq10_hyp (m : ℕ) : √8 * m / π ≤ √8 * m / π := le_rfl

theorem chebAngle_one : chebAngle 1 0 = π / 4 := by
  simp [chebAngle]

theorem chebNode_one : chebNode 1 0 = 1 / 2 := by
  rw [chebNode, Fin.val_zero, chebAngle_one, sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem chebCoeff_one : chebCoeff 1 0 = 1 := by
  rw [chebCoeff, Fin.val_zero, chebAngle_one, cot_eq_cos_div_sin, sin_pi_div_four, cos_pi_div_four]
  have : (√2 / 2 : ℝ) ≠ 0 := by positivity
  simp [this]

/-- For `m = 1` the order conditions say `∑_j a_j = 1`. -/
theorem orderConditions_one {M : ℕ} (k a : Fin M → ℝ) :
    OrderConditions 1 k a ↔ ∑ j, a j = 1 := by
  constructor
  · intro h
    simpa using h 0 one_pos
  · intro h l hl
    have : l = 0 := by omega
    subst this
    simpa using h

/-- The Chebyshev solution for `m = 1` satisfies the order conditions. -/
theorem eq9_one : OrderConditions 1 (chebExp 1) (chebCoeff 1) := by
  rw [orderConditions_one]
  simp [chebCoeff_one]

/-- `multiproduct` with one term `a = 1`, `k = 1` is the base formula. -/
theorem multiproduct_single {ι : Type} [Fintype ι] [DecidableEq ι] (U : ℝ → Matrix ι ι ℂ)
    (Δ : ℝ) : multiproduct U (fun _ : Fin 1 => 1) (fun _ => 1) Δ = U Δ := by
  simp [multiproduct]

/-- `symmetricU2` for two terms is the symmetric product of (1):
`e^{−ih₀Δ/2} e^{−ih₁Δ/2} e^{−ih₁Δ/2} e^{−ih₀Δ/2}`. -/
theorem symmetricU2_two {ι : Type} [Fintype ι] [DecidableEq ι] (h : Fin 2 → Matrix ι ι ℂ)
    (Δ : ℝ) :
    symmetricU2 h Δ =
      NormedSpace.exp ((Δ * (1 / 2)) • -(Complex.I • h 0)) *
        NormedSpace.exp ((Δ * (1 / 2)) • -(Complex.I • h 1)) *
        (NormedSpace.exp ((Δ * (1 / 2)) • -(Complex.I • h 1)) *
          NormedSpace.exp ((Δ * (1 / 2)) • -(Complex.I • h 0))) := by
  simp [symmetricU2, TROTTER.productFormula, List.ofFn_succ, Fin.revPerm, mul_assoc]

end QCertBench.MPFWELL
