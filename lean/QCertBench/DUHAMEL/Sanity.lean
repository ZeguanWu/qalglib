import QCertBench.DUHAMEL.Statement
import QCertBench.HYBRID.Sanity

/-!
# DUHAMEL: sanity checks for the statement

Everything here is proved; nothing here is part of the statement.

1. **The definitions are the textbook ones.**
   * `SolvesOn T H F X` is `i ∂ₜX(t) = H X(t) + F(t)` at every `t ∈ [0, T]`, with the derivative
     taken within `[0, T]` (`solvesOn_iff`, for `T > 0`).
   * `‖·‖` is LL's `sup_{⟨ψ|ψ⟩=1} ‖A|ψ⟩‖`, as item `HYBRID` showed (`norm_eq_sSup_sphere`).
2. **The hypotheses can hold.** For every `H`, every matrix `X` and every `T`,
   `U(t) = e^{−itH}`, `Ũ(t) = U(t) + tX` and `B(t) = iX − tHX` satisfy every hypothesis of
   `Prop113` (`prop113_hyps`); `B` is not zero when `X` is not.
3. **The bound (1.71) is attained.** With `H = 0`, `U = I`, `Ũ(t) = I + tX` and `B = iX`, both
   sides of (1.71) equal `t ‖X‖` (`prop113_tight`).
4. **Issue DUH-1: LL's (1.73), which the statement excludes, needs `E(t)` Hermitian.** With one
   dimension, `H = 0`, `E(t) = i`, `U = 1`
   and `Ũ(t) = eᵗ`, every other hypothesis holds, but `‖Ũ(1) − U(1)‖ = e − 1 > 1 = ∫₀¹ ‖E(s)‖ ds`
   (`eq173_fails_without_hermitian`).
-/

namespace QCertBench.DUHAMEL

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- `i • (−(i • Y)) = Y`. -/
theorem I_smul_neg_I_smul (Y : Matrix ι ι ℂ) : Complex.I • -(Complex.I • Y) = Y := by
  rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

/-- `SolvesOn T H F X` is LL's `i ∂ₜX(t) = H X(t) + F(t)` at every `t ∈ [0, T]`. For `T > 0`
the derivative within `[0, T]` is unique, so this is the same as asking `X` to be differentiable
within `[0, T]` with `i • derivWithin X [0, T] t = H X(t) + F(t)`. -/
theorem solvesOn_iff {T : ℝ} (hT : 0 < T) (H : Matrix ι ι ℂ) (F X : ℝ → Matrix ι ι ℂ) :
    SolvesOn T H F X ↔ ∀ t ∈ Set.Icc 0 T,
      DifferentiableWithinAt ℝ X (Set.Icc 0 T) t ∧
        Complex.I • derivWithin X (Set.Icc 0 T) t = H * X t + F t := by
  constructor
  · intro h t ht
    refine ⟨(h t ht).differentiableWithinAt, ?_⟩
    rw [(h t ht).derivWithin (uniqueDiffOn_Icc hT t ht), I_smul_neg_I_smul]
  · intro h t ht
    have hd := (h t ht).1.hasDerivWithinAt
    convert hd using 1
    rw [← (h t ht).2, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

/-- The norm is LL's operator norm `sup_{⟨ψ|ψ⟩=1} ‖A|ψ⟩‖` (p. 20), as item `HYBRID` showed. -/
theorem norm_eq_sSup_sphere (A : Matrix ι ι ℂ) :
    ‖A‖ = sSup ((fun ψ => ‖toEuclideanLin A ψ‖) '' Metric.sphere (0 : EuclideanSpace ℂ ι) 1) :=
  QCertBench.HYBRID.norm_eq_sSup_sphere A

/-- `t ↦ e^{tA}` has derivative `A e^{tA}` (Mathlib's `hasDerivAt_exp_smul_const'`). -/
theorem hasDerivAt_exp_smul (A : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A)) (A * NormedSpace.exp (t • A)) t :=
  hasDerivAt_exp_smul_const' A t

/-- `U(t) = e^{−itH}` solves `i∂ₜU = HU` on every `[0, T]`, with `U(0) = I`. -/
theorem solvesOn_exp (H : Matrix ι ι ℂ) (T : ℝ) :
    SolvesOn T H 0 (fun t => NormedSpace.exp (t • -(Complex.I • H))) := by
  intro t _
  convert (hasDerivAt_exp_smul (-(Complex.I • H)) t).hasDerivWithinAt using 1
  simp [neg_mul]

/-- The hypotheses of `Prop113` can hold, with `B ≠ 0`: for every `H`, every `X` and every `T`,
`U(t) = e^{−itH}`, `Ũ(t) = U(t) + tX` and `B(t) = iX − tHX` satisfy them. -/
theorem prop113_hyps (H X : Matrix ι ι ℂ) (T : ℝ) :
    let U : ℝ → Matrix ι ι ℂ := fun t => NormedSpace.exp (t • -(Complex.I • H))
    let V : ℝ → Matrix ι ι ℂ := fun t => U t + t • X
    let B : ℝ → Matrix ι ι ℂ := fun t => Complex.I • X - t • (H * X)
    SolvesOn T H 0 U ∧ SolvesOn T H B V ∧ U 0 = 1 ∧ V 0 = 1 ∧ IntervalIntegrable B volume 0 T := by
  intro U V B
  refine ⟨solvesOn_exp H T, ?_, by simp [U], by simp [V, U], ?_⟩
  · intro t _
    have h : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • -(Complex.I • H)) + u • X)
        (-(Complex.I • H) * NormedSpace.exp (t • -(Complex.I • H)) + (1 : ℝ) • X) t :=
      (hasDerivAt_exp_smul (-(Complex.I • H)) t).add ((hasDerivAt_id t).smul_const X)
    convert h.hasDerivWithinAt using 1
    simp only [V, U, Matrix.mul_add, Matrix.mul_smul, one_smul]
    have hc : H * NormedSpace.exp (t • -(Complex.I • H)) + t • (H * X) +
        (Complex.I • X - t • (H * X)) = H * NormedSpace.exp (t • -(Complex.I • H)) +
          Complex.I • X := by abel
    rw [hc, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, neg_add, neg_neg, neg_mul,
      smul_mul_assoc]
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The bound (1.71) is attained: with `H = 0`, `U = I`, `Ũ(t) = I + tX` and `B = iX` (the case
`H = 0` of `prop113_hyps`), both sides equal `t ‖X‖`. -/
theorem prop113_tight (X : Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖((1 : Matrix ι ι ℂ) + t • X) - 1‖ = ∫ _ in (0 : ℝ)..t, ‖Complex.I • X‖ := by
  rw [add_sub_cancel_left, intervalIntegral.integral_const, norm_smul, norm_smul, Complex.norm_I,
    one_mul, Real.norm_eq_abs, abs_of_nonneg ht, sub_zero, smul_eq_mul]

/-- `‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1`. -/
theorem norm_one_fin_one : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_const, norm_one]

/-- **(1.73) needs `E(t)` Hermitian** (issue DUH-1; the statement excludes (1.72)–(1.73)). In one
dimension, `H = 0`, `E(t) = i`, `U(t) = 1` and
`Ũ(t) = eᵗ` satisfy (1.69) with `B = EŨ`, and `E` is integrable, but
`‖Ũ(1) − U(1)‖ = e − 1 > 1 = ∫₀¹ ‖E(s)‖ ds`. Here `Ũ` is not unitary, and `E(t) = i` is not
Hermitian. -/
theorem eq173_fails_without_hermitian :
    let E : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ => Complex.I • 1
    let U : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ => 1
    let V : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun t => Real.exp t • 1
    (0 : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian ∧ SolvesOn 1 0 0 U ∧
      SolvesOn 1 0 (fun s => E s * V s) V ∧ U 0 = 1 ∧ V 0 = 1 ∧ IntervalIntegrable E volume 0 1 ∧
      ∫ s in (0 : ℝ)..1, ‖E s‖ < ‖V 1 - U 1‖ := by
  intro E U V
  refine ⟨isHermitian_zero, ?_, ?_, rfl, by simp [V], intervalIntegrable_const, ?_⟩
  · intro t _
    convert (hasDerivAt_const t (1 : Matrix (Fin 1) (Fin 1) ℂ)).hasDerivWithinAt using 1
    simp
  · intro t _
    convert ((Real.hasDerivAt_exp t).smul_const (1 : Matrix (Fin 1) (Fin 1) ℂ)).hasDerivWithinAt
      using 1
    simp only [E, V, Matrix.zero_mul, zero_add, smul_mul_assoc, Matrix.one_mul, smul_smul,
      Complex.I_mul_I, neg_one_smul, neg_neg]
  · have hV : Real.exp 1 • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 1 = (Real.exp 1 - 1) • 1 := by
      rw [sub_smul, one_smul]
    have he : 1 + 1 < Real.exp 1 := Real.add_one_lt_exp one_ne_zero
    simp only [E, U, V]
    rw [intervalIntegral.integral_const, sub_zero, one_smul, norm_smul, Complex.norm_I, one_mul,
      norm_one_fin_one, hV, norm_smul, norm_one_fin_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith

end QCertBench.DUHAMEL
