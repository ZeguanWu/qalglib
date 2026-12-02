import QCertBench.SCHROD.Even

/-!
# SCHROD: the Fourier transform in `p` (Eqs. (5), (15))

* `e^{−|p|} ≤ 2/(1 + p²)` (from `e^{|p|} ≥ 1 + |p| + p²/2`), so `e^{−|p|}` and its translates are
  integrable, and so is the evenly extended solution (`integrable_evenSol`).
* With `Φ(η) = ∫ e^{iqη}e^{−|q|} dq`, a translate transforms as
  `∫ e^{ipη}e^{−|p + c|} dp = e^{−icη}Φ(η)` (`integral_kernel_translate`), so
  `w̃(t, η) = ∑_a e^{−itηλ_a}Φ(η)⟨v_a, u₀⟩v_a` (`fourierP_evenSol`), which is `e^{−itηH}w̃(0, η)`.
-/

namespace QCertBench.SCHROD

open Matrix MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Matrix ι ι ℂ} {v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {lam : ι → ℝ}

/-! ## Integrability -/

theorem expNegAbs_le (p : ℝ) : Real.exp (-|p|) ≤ 2 * (1 + p ^ 2)⁻¹ := by
  have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg p)
  rw [sq_abs] at h
  have hpos : 0 < 1 + p ^ 2 := by positivity
  have hexp : 0 < Real.exp |p| := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hexp hpos]
  nlinarith [abs_nonneg p]

theorem integrable_expNegAbs : Integrable (fun p : ℝ => Real.exp (-|p|)) := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono' ?_ ?_
  · exact (by fun_prop : Continuous fun p : ℝ => Real.exp (-|p|)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact expNegAbs_le p

theorem integrable_expNegAbs_add (c : ℝ) : Integrable (fun p : ℝ => Real.exp (-|p + c|)) :=
  integrable_expNegAbs.comp_add_right c

/-- The kernel `e^{ipη}` has modulus one. -/
theorem norm_kernel (p η : ℝ) : ‖Complex.exp (Complex.I * ((p * η : ℝ) : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `p ↦ e^{ipη}e^{−|p + c|}` is integrable. -/
theorem integrable_kernel (η c : ℝ) :
    Integrable (fun p : ℝ => Complex.exp (Complex.I * ((p * η : ℝ) : ℂ)) *
      ((Real.exp (-|p + c|) : ℝ) : ℂ)) := by
  refine (integrable_expNegAbs_add c).mono' ?_ ?_
  · exact (by fun_prop : Continuous fun p : ℝ => Complex.exp (Complex.I * ((p * η : ℝ) : ℂ)) *
      ((Real.exp (-|p + c|) : ℝ) : ℂ)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun p => by
      rw [norm_mul, norm_kernel, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]

theorem integrable_evenSol (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam : ι → ℝ)
    (u₀ : EuclideanSpace ℂ ι) (t : ℝ) : Integrable (evenSol v lam u₀ t) := by
  unfold evenSol
  refine integrable_finsetSum _ fun a _ => ?_
  exact (((integrable_expNegAbs_add (lam a * t)).ofReal (𝕜 := ℂ)).mul_const _).smul_const _

/-! ## The transform -/

/-- `Φ(η) = ∫ e^{iqη}e^{−|q|} dq`. -/
def Φ (η : ℝ) : ℂ :=
  ∫ q : ℝ, Complex.exp (Complex.I * ((q * η : ℝ) : ℂ)) * ((Real.exp (-|q|) : ℝ) : ℂ)

/-- `∫ e^{ipη}e^{−|p + c|} dp = e^{−icη}Φ(η)`. -/
theorem integral_kernel_translate (η c : ℝ) :
    (∫ p : ℝ, Complex.exp (Complex.I * ((p * η : ℝ) : ℂ)) * ((Real.exp (-|p + c|) : ℝ) : ℂ)) =
      Complex.exp (-(Complex.I * ((c * η : ℝ) : ℂ))) * Φ η := by
  set F : ℝ → ℂ := fun q => Complex.exp (Complex.I * ((q * η : ℝ) : ℂ)) *
    ((Real.exp (-|q|) : ℝ) : ℂ)
  have hF : ∀ p : ℝ, Complex.exp (Complex.I * ((p * η : ℝ) : ℂ)) * ((Real.exp (-|p + c|) : ℝ) : ℂ) =
      Complex.exp (-(Complex.I * ((c * η : ℝ) : ℂ))) * F (p + c) := by
    intro p
    simp only [F]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hF]
  rw [integral_const_mul, integral_add_right_eq_self F c]
  rfl

/-- `∫ e^{ipη}(g(p)c) • x dp = ((∫ e^{ipη}g(p) dp) c) • x`. -/
theorem integral_kernel_smul (η a : ℝ) (c : ℂ) (x : EuclideanSpace ℂ ι) :
    (∫ p : ℝ, Complex.exp (Complex.I * ((p * η : ℝ) : ℂ)) •
        ((((Real.exp (-|p + a|) : ℝ) : ℂ) * c) • x)) =
      ((∫ p : ℝ, Complex.exp (Complex.I * ((p * η : ℝ) : ℂ)) * ((Real.exp (-|p + a|) : ℝ) : ℂ)) *
        c) • x := by
  simp_rw [smul_smul, ← mul_assoc]
  rw [integral_smul_const, integral_mul_const]

theorem fourierP_evenSol (u₀ : EuclideanSpace ℂ ι) (t η : ℝ) :
    fourierP (evenSol v lam u₀ t) η =
      ∑ a, (Complex.exp (-(Complex.I * ((t * η * lam a : ℝ) : ℂ))) * Φ η * ⟪v a, u₀⟫_ℂ) • v a := by
  unfold fourierP evenSol
  simp_rw [Finset.smul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_kernel_smul, integral_kernel_translate]
    congr 4
    push_cast
    ring
  · intro a _
    have h := (integrable_kernel η (lam a * t)).smul_const (⟪v a, u₀⟫_ℂ • v a)
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [smul_smul, mul_assoc]

theorem fourierP_evenSol_zero (u₀ : EuclideanSpace ℂ ι) (η : ℝ) :
    fourierP (evenSol v lam u₀ 0) η = Φ η • u₀ := by
  rw [fourierP_evenSol]
  conv_rhs => rw [← sum_repr v u₀]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul]
  simp

theorem fourierP_evol (hv : IsEigenbasis H v lam) (u₀ : EuclideanSpace ℂ ι) (t η : ℝ) :
    fourierP (evenSol v lam u₀ t) η =
      mv (DUHAMEL.evol (((η : ℝ) : ℂ) • H) t) (fourierP (evenSol v lam u₀ 0) η) := by
  rw [fourierP_evenSol, fourierP_evenSol_zero, map_smul]
  conv_rhs => rw [← sum_repr v u₀]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, evol_eigen hv, smul_smul, smul_smul]
  congr 1
  ring

theorem fourier_holds (ι : Type) [Fintype ι] [DecidableEq ι] : Fourier ι := by
  intro H v lam u₀ _ hv t η
  refine ⟨integrable_evenSol v lam u₀ t, fourierP_evol hv u₀ t η, ?_⟩
  have hfun : (fun s => fourierP (evenSol v lam u₀ s) η) =
      fun s => mv (DUHAMEL.evol (((η : ℝ) : ℂ) • H) s) (fourierP (evenSol v lam u₀ 0) η) :=
    funext fun s => fourierP_evol hv u₀ s η
  rw [hfun]
  have h := hasDerivAt_mv (DUHAMEL.hasDerivAt_evol (((η : ℝ) : ℂ) • H) t)
    (fourierP (evenSol v lam u₀ 0) η)
  refine h.congr_deriv ?_
  rw [mv_mul, mv_neg, mv_smul_mat, ← fourierP_evol hv u₀ t η]

end

end QCertBench.SCHROD
