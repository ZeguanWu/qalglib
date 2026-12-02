import QCertBench.RANDDEPHASE.Statement
import QCertBench.SCHROD.Basic
import QCertBench.DENSITY.Basic
import QCertBench.LCHS.Bounds

/-!
# RANDDEPHASE: basic facts

* Matrices on vectors: `mv Aᴴ` is the adjoint of `mv A` (`inner_mv_conjTranspose`);
  `|ψ⟩⟨ψ| x = ⟨ψ, x⟩ ψ` (`mv_ketbra`); products with `|u⟩⟨v|` (`mul_outer`, `outer_mul`,
  `outer_smul_smul`).
* The evolution (item DUHAMEL's `evol`): it commutes with every matrix that commutes with `H`
  (`commute_evol_of_commute`), and `e^{−itH}u = e^{−itE}u` on an eigenvector (`mv_evol_eigen`, from
  item SCHROD's `mv_exp_eigen`).
* Integrals through continuous linear maps: `mv_integral`, `conjTranspose_integral`,
  `trace_integral`, `inner_integral`, `mul_integral_mul`.
* The characteristic function of the uniform time: `Φ_τ(0) = 1`, the closed form
  `(e^{iωτ} − 1)/(iωτ)` (Mathlib's `integral_exp_mul_complex`), `|Φ_τ(ω)| ≤ 2/(|ω|τ)` and
  `|Φ_τ| ≤ 1`.
-/

namespace QCertBench.RANDDEPHASE

open Matrix MeasureTheory QCertBench.DENSITY QCertBench.SCHROD
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Matrices on vectors -/

/-- `mv Aᴴ` is the adjoint of `mv A`. -/
lemma mv_conjTranspose (A : Matrix ι ι ℂ) : mv Aᴴ = ContinuousLinearMap.adjoint (mv A) := by
  rw [mv, ← star_eq_conjTranspose, map_star, ContinuousLinearMap.star_eq_adjoint]

/-- `⟨A†x, y⟩ = ⟨x, Ay⟩`. -/
lemma inner_mv_conjTranspose (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    ⟪mv Aᴴ x, y⟫_ℂ = ⟪x, mv A y⟫_ℂ := by
  rw [mv_conjTranspose, ContinuousLinearMap.adjoint_inner_left]

/-- `⟨Ax, y⟩ = ⟨x, Ay⟩` for Hermitian `A`. -/
lemma inner_mv_of_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x y : EuclideanSpace ℂ ι) :
    ⟪mv A x, y⟫_ℂ = ⟪x, mv A y⟫_ℂ := by
  rw [← inner_mv_conjTranspose, hA.eq]

/-- `|ψ⟩⟨ψ| x = ⟨ψ, x⟩ ψ`. -/
lemma mv_ketbra (ψ x : EuclideanSpace ℂ ι) : mv (ketbra ψ) x = ⟪ψ, x⟫_ℂ • ψ := by
  ext i
  rw [mv_apply]
  simp only [ketbra_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Pi.star_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `A |u⟩⟨v| = |Au⟩⟨v|`. -/
lemma mul_outer (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    A * SVD.outer u v = SVD.outer (mv A u) v := by
  ext i j
  simp only [mul_apply, SVD.outer, of_apply, mv_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `|u⟩⟨v| B = |u⟩⟨B†v|`. -/
lemma outer_mul (u v : EuclideanSpace ℂ ι) (B : Matrix ι ι ℂ) :
    SVD.outer u v * B = SVD.outer u (mv Bᴴ v) := by
  ext i j
  simp only [mul_apply, SVD.outer, of_apply, mv_apply, conjTranspose_apply, star_sum, star_mul',
    star_star, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype ι] [DecidableEq ι] in
/-- `|au⟩⟨bv| = a b̄ |u⟩⟨v|`. -/
lemma outer_smul_smul (a b : ℂ) (u v : EuclideanSpace ℂ ι) :
    SVD.outer (a • u) (b • v) = (a * star b) • SVD.outer u v := by
  ext i j
  simp only [SVD.outer, of_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, star_mul']
  ring

/-- For an orthogonal projector `A` (Hermitian and idempotent), `‖Ax‖ ≤ ‖x‖`. -/
lemma norm_mv_le_of_proj {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAA : A * A = A)
    (x : EuclideanSpace ℂ ι) : ‖mv A x‖ ≤ ‖x‖ := by
  have h1 : ⟪mv A x, mv A x⟫_ℂ = ⟪mv A x, x⟫_ℂ := by
    rw [inner_mv_of_isHermitian hA, ← mv_mul, hAA, inner_mv_of_isHermitian hA]
  have h2 : ‖mv A x‖ ^ 2 ≤ ‖mv A x‖ * ‖x‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) (mv A x) x
    rw [← h1, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at this
    exact this
  rcases (norm_nonneg (mv A x)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg x
  · nlinarith

/-! ## The evolution -/

/-- A matrix that commutes with `H` commutes with `e^{−itH}`. -/
lemma commute_evol_of_commute {Q H : Matrix ι ι ℂ} (h : Q * H = H * Q) (t : ℝ) :
    Q * DUHAMEL.evol H t = DUHAMEL.evol H t * Q := by
  have hc : Commute Q H := h
  have : Commute Q (DUHAMEL.evol H t) :=
    Commute.exp_right ((hc.smul_right Complex.I).neg_right.smul_right t)
  exact this.eq

/-- `e^{−itH}u = e^{−itE}u` for an eigenvector `Hu = Eu`. -/
lemma mv_evol_eigen {H : Matrix ι ι ℂ} {u : EuclideanSpace ℂ ι} {E : ℝ}
    (hu : mv H u = (E : ℂ) • u) (t : ℝ) :
    mv (DUHAMEL.evol H t) u = Complex.exp (-(Complex.I * t * E)) • u := by
  have h : mv (t • -(Complex.I • H)) u = (-(Complex.I * t * E)) • u := by
    rw [mv_real_smul_mat, mv_neg, mv_smul_mat, hu, smul_smul, smul_neg, smul_smul, ← neg_smul]
    congr 1
    ring
  rw [DUHAMEL.evol, mv_exp_eigen h]

/-- `e^{itH} = (e^{−itH})†` for Hermitian `H`, in the form used below. -/
lemma conjTranspose_evol_neg {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (DUHAMEL.evol H (-t))ᴴ = DUHAMEL.evol H t := by
  rw [DUHAMEL.conjTranspose_evol hH, neg_neg]

/-- The integrand `t ↦ e^{−itH} ρ e^{itH}` is continuous. -/
lemma continuous_conjEvol (H ρ : Matrix ι ι ℂ) :
    Continuous fun t : ℝ => DUHAMEL.evol H t * ρ * DUHAMEL.evol H (-t) :=
  ((DUHAMEL.continuous_evol H).mul continuous_const).mul
    ((DUHAMEL.continuous_evol H).comp continuous_neg)

lemma intervalIntegrable_conjEvol (H ρ : Matrix ι ι ℂ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => DUHAMEL.evol H t * ρ * DUHAMEL.evol H (-t)) volume a b :=
  (continuous_conjEvol H ρ).intervalIntegrable a b

/-! ## Integrals through continuous linear maps -/

/-- `(∫ F) x = ∫ F(t) x`. -/
lemma mv_integral {F : ℝ → Matrix ι ι ℂ} {a b : ℝ} (hF : IntervalIntegrable F volume a b)
    (x : EuclideanSpace ℂ ι) : mv (∫ t in a..b, F t) x = ∫ t in a..b, mv (F t) x :=
  ((LCHS.applyCLM x).intervalIntegral_comp_comm hF).symm

/-- `X ↦ Xᴴ` as a continuous `ℝ`-linear map. -/
def conjTransposeCLM : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => Xᴴ
      map_add' := fun X Y => conjTranspose_add X Y
      map_smul' := fun r X => by simp [conjTranspose_smul] }

/-- `(∫ F)ᴴ = ∫ F(t)ᴴ`. -/
lemma conjTranspose_integral {F : ℝ → Matrix ι ι ℂ} {a b : ℝ}
    (hF : IntervalIntegrable F volume a b) :
    (∫ t in a..b, F t)ᴴ = ∫ t in a..b, (F t)ᴴ :=
  (conjTransposeCLM.intervalIntegral_comp_comm hF).symm

/-- `tr ∫ F = ∫ tr F(t)`. -/
lemma trace_integral {F : ℝ → Matrix ι ι ℂ} {a b : ℝ} (hF : IntervalIntegrable F volume a b) :
    trace (∫ t in a..b, F t) = ∫ t in a..b, trace (F t) :=
  ((LinearMap.toContinuousLinearMap (traceLinearMap ι ℂ ℂ)).intervalIntegral_comp_comm hF).symm

omit [DecidableEq ι] in
/-- `⟨y, ∫ f⟩ = ∫ ⟨y, f(t)⟩`. -/
lemma inner_integral {f : ℝ → EuclideanSpace ℂ ι} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (y : EuclideanSpace ℂ ι) :
    ⟪y, ∫ t in a..b, f t⟫_ℂ = ∫ t in a..b, ⟪y, f t⟫_ℂ :=
  ((innerSL ℂ y).intervalIntegral_comp_comm hf).symm

/-- `A (∫ F) B = ∫ A F(t) B`. -/
lemma mul_integral_mul {F : ℝ → Matrix ι ι ℂ} {a b : ℝ} (hF : IntervalIntegrable F volume a b)
    (A B : Matrix ι ι ℂ) : A * (∫ t in a..b, F t) * B = ∫ t in a..b, A * F t * B :=
  ((ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℂ) A B).intervalIntegral_comp_comm hF).symm

/-- `mv (r • M) = (r : ℂ) • mv M` for real `r`, on `randEvol`'s prefactor. -/
lemma mv_randEvol (H : Matrix ι ι ℂ) (τ : ℝ) (ρ : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    mv (randEvol H τ ρ) x =
      ((τ⁻¹ : ℝ) : ℂ) • ∫ t in (0 : ℝ)..τ, mv (DUHAMEL.evol H t * ρ * DUHAMEL.evol H (-t)) x := by
  rw [randEvol, mv_real_smul_mat, mv_integral (intervalIntegrable_conjEvol H ρ 0 τ)]

/-! ## The characteristic function of the uniform time -/

lemma uniformCharFun_zero {τ : ℝ} (hτ : 0 < τ) : uniformCharFun τ 0 = 1 := by
  unfold uniformCharFun
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
  exact inv_mul_cancel₀ hτ'

/-- `Φ_τ(ω) = (e^{iωτ} − 1)/(iωτ)` for `ω ≠ 0`. -/
lemma uniformCharFun_eq {τ ω : ℝ} (hτ : 0 < τ) (hω : ω ≠ 0) :
    uniformCharFun τ ω = (Complex.exp (Complex.I * ω * τ) - 1) / (Complex.I * ω * τ) := by
  unfold uniformCharFun
  have hc : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hω)
  rw [integral_exp_mul_complex hc]
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp

/-- `|Φ_τ(ω)| ≤ 2/(|ω|τ)` for `ω ≠ 0`. -/
lemma norm_uniformCharFun_le {τ ω : ℝ} (hτ : 0 < τ) (hω : ω ≠ 0) :
    ‖uniformCharFun τ ω‖ ≤ 2 / (|ω| * τ) := by
  rw [uniformCharFun_eq hτ hω, norm_div]
  have h1 : ‖Complex.exp (Complex.I * ω * τ) - 1‖ ≤ 2 := by
    calc ‖Complex.exp (Complex.I * ω * τ) - 1‖
        ≤ ‖Complex.exp (Complex.I * ω * τ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
        rw [show Complex.I * (ω : ℂ) * (τ : ℂ) = ((ω * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, norm_one]
        norm_num
  have h2 : ‖Complex.I * (ω : ℂ) * (τ : ℂ)‖ = |ω| * τ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hτ]
  rw [h2]
  have hpos : 0 < |ω| * τ := mul_pos (abs_pos.mpr hω) hτ
  exact div_le_div_of_nonneg_right h1 hpos.le

/-- `|Φ_τ(ω)| ≤ 1` for `τ > 0`. -/
lemma norm_uniformCharFun_le_one {τ : ℝ} (hτ : 0 < τ) (ω : ℝ) : ‖uniformCharFun τ ω‖ ≤ 1 := by
  unfold uniformCharFun
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have h : ‖∫ t in (0 : ℝ)..τ, Complex.exp (Complex.I * ω * t)‖ ≤ 1 * |τ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => ?_
    rw [show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact (Complex.norm_exp_ofReal_mul_I _).le
  rw [sub_zero, abs_of_pos hτ, one_mul] at h
  calc τ⁻¹ * ‖∫ t in (0 : ℝ)..τ, Complex.exp (Complex.I * ω * t)‖ ≤ τ⁻¹ * τ := by gcongr
    _ = 1 := inv_mul_cancel₀ hτ.ne'

end

end QCertBench.RANDDEPHASE
