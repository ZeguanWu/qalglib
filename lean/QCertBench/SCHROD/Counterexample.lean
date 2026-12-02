import QCertBench.SCHROD.Projection

/-!
# SCHROD: the counterexample of SCHR-3

`H = diag(−1, 1)` with the standard basis and eigenvalues `−1, 1`, `u₀ = (1, 1)/√2`, `t = 1`,
`p = 1/2`: `u(1) = (e, e^{−1})/√2` (`heatSol_ex`, from `heatSol_eq_sum`) while
`e^{1/2}w(1, 1/2) = (e^{1/2}e^{−1/2}, e^{1/2}e^{−3/2})/√2 = (1, e^{−1})/√2` (`evenSol_ex`); the first
components differ because `e ≠ 1`.
-/

namespace QCertBench.SCHROD

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

section Coordinates

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A coordinate is the inner product with a standard basis vector. -/
theorem apply_eq_inner_basisFun (x : EuclideanSpace ℂ n) (i : n) :
    x i = ⟪EuclideanSpace.basisFun n ℂ i, x⟫_ℂ := by
  rw [← OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_repr]

theorem basisFun_apply_apply (a i : n) :
    (EuclideanSpace.basisFun n ℂ a) i = if i = a then 1 else 0 := by
  rw [apply_eq_inner_basisFun, orthonormal_iff_ite.1 (EuclideanSpace.basisFun n ℂ).orthonormal i a]

/-- In the standard basis, `w(t, p)_i = e^{−|p + λ_i t|}(u₀)_i`. -/
theorem evenSol_basisFun_apply (lam : n → ℝ) (u₀ : EuclideanSpace ℂ n) (t p : ℝ) (i : n) :
    evenSol (EuclideanSpace.basisFun n ℂ) lam u₀ t p i =
      ((Real.exp (-|p + lam i * t|) : ℝ) : ℂ) * u₀ i := by
  conv_lhs => rw [apply_eq_inner_basisFun]
  rw [evenSol, inner_sum_smul, ← apply_eq_inner_basisFun]

/-- In the standard basis, `u(t)_i = e^{−λ_i t}(u₀)_i`. -/
theorem heatSol_basisFun_apply {H : Matrix n n ℂ} {lam : n → ℝ}
    (hv : IsEigenbasis H (EuclideanSpace.basisFun n ℂ) lam) (u₀ : EuclideanSpace ℂ n) (t : ℝ)
    (i : n) : heatSol H u₀ t i = ((Real.exp (-(lam i * t)) : ℝ) : ℂ) * u₀ i := by
  rw [heatSol_eq_sum hv]
  conv_lhs => rw [apply_eq_inner_basisFun]
  rw [inner_sum_smul, ← apply_eq_inner_basisFun]

end Coordinates

theorem eigenbasis_ex :
    IsEigenbasis Hex (EuclideanSpace.basisFun (Fin 2) ℂ) ![-1, 1] := by
  intro a
  ext i
  rw [mv_eq, Hex, PiLp.smul_apply]
  change (diagonal ![(-1 : ℂ), 1] *ᵥ WithLp.ofLp (EuclideanSpace.basisFun (Fin 2) ℂ a)) i = _
  rw [mulVec_diagonal]
  change _ * (EuclideanSpace.basisFun (Fin 2) ℂ a) i = _ • (EuclideanSpace.basisFun (Fin 2) ℂ a) i
  rw [basisFun_apply_apply]
  fin_cases a <;> fin_cases i <;> simp

theorem hex_isHermitian : Hex.IsHermitian := by
  rw [IsHermitian, Hex, diagonal_conjTranspose]
  congr 1
  funext i
  fin_cases i <;> simp

theorem u₀ex_apply (i : Fin 2) : u₀ex i = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  fin_cases i <;> rfl

theorem heatSol_ex :
    heatSol Hex u₀ex 1 =
      WithLp.toLp 2 ![((Real.exp 1 / Real.sqrt 2 : ℝ) : ℂ), ((Real.exp (-1) / Real.sqrt 2 : ℝ) : ℂ)] := by
  ext i
  rw [heatSol_basisFun_apply eigenbasis_ex, u₀ex_apply]
  fin_cases i <;> simp [div_eq_mul_inv]

theorem evenSol_ex :
    ((Real.exp (1 / 2) : ℝ) : ℂ) • evenSol (EuclideanSpace.basisFun (Fin 2) ℂ) ![-1, 1] u₀ex 1 (1 / 2) =
      WithLp.toLp 2 ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((Real.exp (-1) / Real.sqrt 2 : ℝ) : ℂ)] := by
  have e0 : Real.exp (1 / 2) * Real.exp (-|(1 / 2 : ℝ) + -1 * 1|) = 1 := by
    rw [← Real.exp_add]
    norm_num [abs_of_neg]
  have e1 : Real.exp (1 / 2) * Real.exp (-|(1 / 2 : ℝ) + 1 * 1|) = Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  ext i
  rw [PiLp.smul_apply, evenSol_basisFun_apply, u₀ex_apply, smul_eq_mul, ← mul_assoc,
    ← Complex.ofReal_mul]
  fin_cases i
  · change ((Real.exp (1 / 2) * Real.exp (-|(1 / 2 : ℝ) + -1 * 1|) : ℝ) : ℂ) * _ = _
    rw [e0]
    simp
  · change ((Real.exp (1 / 2) * Real.exp (-|(1 / 2 : ℝ) + 1 * 1|) : ℝ) : ℂ) * _ = _
    rw [e1]
    simp [div_eq_mul_inv]

theorem counterexample_holds : Counterexample := by
  refine ⟨eigenbasis_ex, heatSol_ex, evenSol_ex, fun h => ?_⟩
  have h' := h Hex (EuclideanSpace.basisFun (Fin 2) ℂ) ![-1, 1] u₀ex 1 (1 / 2) hex_isHermitian
    eigenbasis_ex zero_le_one (by norm_num)
  rw [evenSol_ex, heatSol_ex] at h'
  have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 0) h'
  simp only [Matrix.cons_val_zero] at h0
  have hreal : 1 / Real.sqrt 2 = Real.exp 1 / Real.sqrt 2 := Complex.ofReal_injective h0
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have he : Real.exp 1 = 1 := by
    rw [div_eq_div_iff hs hs] at hreal
    exact (mul_right_cancel₀ hs hreal).symm
  have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
  linarith

end

end QCertBench.SCHROD
