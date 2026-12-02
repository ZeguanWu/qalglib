import QCertBench.CTDTWALK.Theorems
import QCertBench.CTDTWALK.Sanity

/-!
# CTDTWALK: the printed (8) and (17) (issues CTDTWALK-1, CTDTWALK-2)

* (8): for `exH = [[1, −1], [−1, 1]]` and `λ = 0`, the printed `|μ_+⟩ ∝ (1 − e^{i arccos 0}S)T|λ⟩`
  is, by `Theorem1`'s computation with `σ = −1`, an eigenvector of `U` with eigenvalue
  `−e^{−i arcsin 0} = −1`, while (8) assigns it `μ_+ = 1`.
* (17): for `H = (1)` and `τ = 1`, `T†((1 − iS)/√2)(iU)((1 + iS)/√2)T = p_1(1) = −1`, so the left side
  of (17) is `|−1 − e^{−i}| = √(2 + 2 cos 1) > π/2`, the right side.
-/

namespace QCertBench.CTDTWALK

open Matrix Polynomial
open QCertBench.QUBITIZATION (mv)
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **Issue CTDTWALK-1.** -/
theorem printedEq8 : PrintedEq8 := by
  obtain ⟨hin, -, hx, heig⟩ := ex_hyps
  have hl : |(0 : ℝ)| < 1 := by simp
  obtain ⟨-, hn2, he2⟩ := theorem1_abstract (isoT_isometry hin) (isoT_swap hin) hl hx heig
  refine ⟨hin, heig, ?_, ?_, ?_⟩
  · intro h0
    rw [h0, smul_zero, norm_zero] at hn2
    exact zero_ne_one hn2
  · rw [he2, Real.arcsin_zero]
    simp
  · rw [Real.arcsin_zero]
    simp

lemma absMat_one1 : absMat (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
  ext i j
  fin_cases i; fin_cases j; simp [absMat]

lemma simPoly_one_eval_one : (simPoly 1).eval (1 : ℂ) = -1 := by
  simp only [simPoly, coef, eval_mul, eval_add, eval_sub, eval_neg, eval_C, eval_X, eval_one]
  linear_combination (1 / 2 : ℂ) * Complex.I_sq

lemma norm_sq_neg_one_sub_exp :
    ‖(-1 : ℂ) - Complex.exp (-Complex.I)‖ ^ 2 = 2 + 2 * Real.cos 1 := by
  rw [Complex.sq_norm, Complex.normSq_apply,
    show -Complex.I = ((-1 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.neg_im,
    Complex.one_im, Complex.add_im, Complex.mul_im]
  nlinarith [Real.sin_sq_add_cos_sq 1]

/-- **Issue CTDTWALK-2.** -/
theorem printedEq17 : PrintedEq17 := by
  have hin := one_isInput
  refine ⟨hin, ?_⟩
  have hN : hNorm (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
    rw [hNorm, absMat_one1, norm_one]; simp
  have hR : hRatio (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
    rw [hRatio, absMat_one1, norm_one]; norm_num
  rw [walkSim_eq (isoT_isometry hin) (isoT_swap hin), hN, hR]
  have e1 : aeval (1 : Matrix (Fin 1) (Fin 1) ℂ) (simPoly 1) =
      algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) (-1) := by
    rw [show (1 : Matrix (Fin 1) (Fin 1) ℂ) = algebraMap ℂ _ 1 from (map_one _).symm,
      aeval_algebraMap_apply_eq_algebraMap_eval, simPoly_one_eval_one]
  have e2 : NormedSpace.exp ((((1 : ℕ) : ℂ) * -Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) (Complex.exp (-Complex.I)) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
      Complex.exp_eq_exp_ℂ]
    simp
  rw [e1, e2, ← map_sub, norm_algebraMap']
  have hz := norm_sq_neg_one_sub_exp
  have hcos : 1 / 2 - 5 / 96 ≤ Real.cos 1 := by
    have h := Real.cos_bound (x := 1) (by norm_num)
    rw [abs_le] at h
    norm_num at h
    linarith [h.1]
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  by_contra hcon
  push Not at hcon
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hcon 2
  rw [hz] at h2
  norm_num at h2
  nlinarith

end

end QCertBench.CTDTWALK
