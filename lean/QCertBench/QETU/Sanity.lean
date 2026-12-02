import QCertBench.QETU.Statement
import QCertBench.CIRCUIT.Gates

/-!
# QETU: sanity checks

The hypotheses of `QCertBench.QETU.Statement` hold together, and the definitions are what the source
describes, on the cases the brief names:
* `F` constant (`d = 0`): `F = c` with `0 < |c| ≤ 1` meets the hypotheses on `F` of `Theorem1` and
  `Corollary17` (`hyps_const`);
* `d = 2`: `F = 2x² − 1` (`hyps_cheb2`) and the instance's `F = 1 − 2x²` (`hyps_fEx`);
* `H = 0` is Hermitian on every `n`, with `U = e^{−i0} = I` (`evolution_zero`), `V = I`
  (`vOracle_zero`) and `F(cos(0/2)) = F(1)·I` (`fCosHalf_zero`), `F(cos 0) = F(1)·I` (`fCos_zero`);
* the six gates of `rotX` multiply to `e^{iφX}` (`rotX_mat`);
* the instance's phases are symmetric (`phiEx_symmetric`).
-/

namespace QCertBench.QETU

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.QSPSYM QCertBench.QSPCHAR Polynomial Set
open scoped Kronecker

noncomputable section

theorem hyps_const (c : ℝ) (hc : c ≠ 0) (hc1 : |c| ≤ 1) :
    (C c).degree = ((0 : ℕ) : WithBot ℕ) ∧ IsEvenPoly (C c) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, |(C c).eval x| ≤ 1 := by
  refine ⟨by rw [degree_C hc]; rfl, fun k hk => ?_, fun x _ => by rwa [eval_C]⟩
  rw [coeff_C, if_neg]
  rintro rfl
  exact absurd hk (by decide)

theorem hyps_cheb2 :
    (C 2 * X ^ 2 - 1 : ℝ[X]).degree = ((2 : ℕ) : WithBot ℕ) ∧ IsEvenPoly (C 2 * X ^ 2 - 1 : ℝ[X]) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, |(C 2 * X ^ 2 - 1 : ℝ[X]).eval x| ≤ 1 := by
  refine ⟨?_, fun k hk => ?_, fun x hx => ?_⟩
  · compute_degree!
  · simp only [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_one]
    have h2 : k ≠ 2 := by rintro rfl; exact absurd hk (by decide)
    have h0 : k ≠ 0 := by rintro rfl; exact absurd hk (by decide)
    simp [h2, h0]
  · simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
    have h1 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg x]

theorem hyps_fEx :
    fEx.degree = ((2 : ℕ) : WithBot ℕ) ∧ IsEvenPoly fEx ∧ ∀ x ∈ Icc (-1 : ℝ) 1, |fEx.eval x| ≤ 1 := by
  refine ⟨?_, fun k hk => ?_, fun x hx => ?_⟩
  · unfold fEx
    compute_degree!
  · simp only [fEx, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_one]
    have h2 : k ≠ 2 := by rintro rfl; exact absurd hk (by decide)
    have h0 : k ≠ 0 := by rintro rfl; exact absurd hk (by decide)
    simp [h2, h0]
  · simp only [fEx, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
    have h1 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg x]

theorem hermitian_zero (n : ℕ) : (0 : Op n).IsHermitian :=
  isHermitian_zero

theorem evolution_zero (n : ℕ) : evolution (0 : Op n) = 1 := by
  simp [evolution, NormedSpace.exp_zero]

theorem vOracle_zero (n : ℕ) : vOracle (0 : Op n) = 1 := by
  simp only [vOracle, smul_zero, neg_zero, NormedSpace.exp_zero]
  rw [← add_kronecker, proj_zero_add_proj_one, one_kronecker_one, reindex_apply,
    submatrix_one_equiv]

theorem fCosHalf_zero (n : ℕ) (F : ℝ[X]) :
    fCosHalf F (0 : Op n) = algebraMap ℝ (Op n) (F.eval 1) := by
  rw [fCosHalf, cfc_congr (g := fun _ => F.eval 1), cfc_const (F.eval 1) (0 : Op n) (IsSelfAdjoint.zero _)]
  intro x hx
  rw [spectrum.zero_eq, Set.mem_singleton_iff] at hx
  simp [hx]

theorem fCos_zero (n : ℕ) (F : ℝ[X]) : fCos F (0 : Op n) = algebraMap ℝ (Op n) (F.eval 1) := by
  rw [fCos, cfc_congr (g := fun _ => F.eval 1), cfc_const (F.eval 1) (0 : Op n) (IsSelfAdjoint.zero _)]
  intro x hx
  rw [spectrum.zero_eq, Set.mem_singleton_iff] at hx
  simp [hx]

/-- The six gates of `rotX`: `H · X R_φ X · R_{−φ} · H = e^{iφX}`. -/
theorem rotX_mat (φ : ℝ) :
    hadamardMat * pauliXMat * phaseMat φ * pauliXMat * phaseMat (-φ) * hadamardMat = xRot φ := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  set c : ℂ := (Real.cos φ : ℂ) with hc
  set s : ℂ := (Real.sin φ : ℂ) with hs
  have e1 : Complex.exp ((φ : ℂ) * Complex.I) = c + Complex.I * s := by
    rw [hc, hs, Complex.ofReal_cos, Complex.ofReal_sin, Complex.exp_mul_I]
    ring
  have e2 : Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) = c - Complex.I * s := by
    rw [hc, hs, Complex.ofReal_neg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hx : xRot φ = !![c, Complex.I * s; Complex.I * s, c] := rfl
  rw [hx, phaseMat, phaseMat, e1, e2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardMat, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
      | linear_combination (2 * c) * h2
      | linear_combination (2 * Complex.I * s) * h2

theorem phiEx_symmetric : IsSymmetric phiEx := by
  intro j
  fin_cases j <;> rfl

end

end QCertBench.QETU
