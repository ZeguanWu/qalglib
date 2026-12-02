import QCertBench.CTDTWALK.Walk

/-!
# CTDTWALK: the restricted walk is a polynomial in `g = T†ST`

For an isometry `T` with `T†ST = g`, write `V = iU`. From `VT = −ST` and `VST = T − 2STg`
(Chi10 (9)–(10)), `V^τ(T + iST) = T A_τ(g) + ST B_τ(g)` with `A_0 = 1`, `B_0 = i`,
`A_{τ+1} = B_τ`, `B_{τ+1} = −A_τ − 2X B_τ` (`coef`), and so
`T†((1 − iS)/√2)V^τ((1 + iS)/√2)T = p_τ(g)`, `p_τ = ½[(1 − iX)A_τ + (X − i)B_τ]` (`simPoly`).
-/

namespace QCertBench.CTDTWALK

open Matrix Polynomial

noncomputable section

/-- The coefficient polynomials `(A_τ, B_τ)`. -/
def coef : ℕ → Polynomial ℂ × Polynomial ℂ
  | 0 => (1, C Complex.I)
  | n + 1 => ((coef n).2, -(coef n).1 - C 2 * X * (coef n).2)

/-- `p_τ = ½[(1 − iX)A_τ + (X − i)B_τ]`. -/
def simPoly (τ : ℕ) : Polynomial ℂ :=
  C (1 / 2 : ℂ) * ((1 - C Complex.I * X) * (coef τ).1 + (X - C Complex.I) * (coef τ).2)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ × κ) ι ℂ} {g : Matrix ι ι ℂ}

lemma aeval_C_mul (c : ℂ) (p : Polynomial ℂ) : aeval g (C c * p) = c • aeval g p := by
  rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]

lemma pow_rot (hT : Tᴴ * T = 1) (hS : Tᴴ * swapOp κ * T = g) (τ : ℕ) :
    (Complex.I • walkU T) ^ τ * (T + Complex.I • (swapOp κ * T)) =
      T * aeval g (coef τ).1 + swapOp κ * T * aeval g (coef τ).2 := by
  induction τ with
  | zero =>
    simp only [pow_zero, Matrix.one_mul, coef, map_one, Matrix.mul_one, aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.mul_smul]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_assoc, ih]
    simp only [coef, map_sub, map_neg, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_assoc, walkU_mul_T hT]
    rw [Matrix.mul_assoc (walkU T) (swapOp κ) T, walkU_mul_ST hS]
    simp only [Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul,
      Matrix.mul_assoc, smul_smul, Complex.I_mul_I]
    module

/-- `T†((1 − iS)/√2)(iU)^τ((1 + iS)/√2)T = p_τ(g)`. -/
theorem walkSim_eq (hT : Tᴴ * T = 1) (hS : Tᴴ * swapOp κ * T = g) (τ : ℕ) :
    walkSim T τ = aeval g (simPoly τ) := by
  have hSS : Tᴴ * swapOp κ * (swapOp κ * T) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (swapOp κ), swap_mul_self, Matrix.one_mul, hT]
  have hr : (rot 1 : Matrix (κ × κ) (κ × κ) ℂ) * T =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (T + Complex.I • (swapOp κ * T)) := by
    simp only [rot, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Complex.ofReal_one, one_mul]
  have hl : Tᴴ * (rot (-1) : Matrix (κ × κ) (κ × κ) ℂ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Tᴴ - Complex.I • (Tᴴ * swapOp κ)) := by
    simp only [rot, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_mul, neg_smul, sub_eq_add_neg, Matrix.mul_neg]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; ring
  rw [walkSim, Matrix.mul_assoc, Matrix.mul_assoc (Tᴴ * rot (-1)), hr, hl, Matrix.mul_smul,
    pow_rot hT hS τ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  simp only [simPoly, map_add, map_mul, map_sub, map_one, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_assoc,
    hT, hS]
  rw [show Tᴴ * swapOp κ * swapOp κ * T = 1 by rw [← hSS]; simp only [Matrix.mul_assoc]]
  simp only [Matrix.one_mul, smul_sub, smul_add, smul_smul]

end

end QCertBench.CTDTWALK
