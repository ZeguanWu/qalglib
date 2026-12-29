import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import QAlgLib.MATCONC2.StatementB1

/-!
# MATCONC3: the Gaussian facts in the proof of Hanson–Wright

`RV13`: Rudelson and Vershynin, arXiv:1306.2872v3, proof of Theorem 1.1, Steps 3 and 4. The proof
states these facts and does not prove them:

* the moment generating function of the normal law, `E exp(s g) = exp(s²/2)`, here for a linear form
  in a vector of independent standard Gaussians (`integral_exp_sum_gauss`; Mathlib's
  `mgf_id_gaussianReal`);
* the χ² moment generating function, `E exp(t g²) = (1 − 2t)^{−1/2}` for `t < 1/2`
  (`integral_exp_mul_sq_gauss`; Mathlib's Gaussian integral);
* rotation invariance: `‖Bg‖²` has the law of `∑_k s_k² g_k²`, with `s_k` the singular values of `B`.
  Here `s_k²` are the eigenvalues of `BᴴB`, and the law of `g` is written in the orthonormal basis of
  their eigenvectors by Mathlib's `stdGaussian_eq_map_pi_orthonormalBasis` (`integral_exp_quad_eq`);
* the numeric inequality `(1 − z)^{−1/2} ≤ e^z` for `0 ≤ z ≤ 1/2` (`inv_sqrt_one_sub_le_exp`), from the
  convexity of `exp` and `e ≥ 2`.

`integral_exp_quad_le` puts them together as Step 4 does: `E exp(θ‖Bg‖²) ≤ exp(2θ‖B‖_F²)` when
`θ‖B‖² ≤ 1/4`, with `max_k s_k² = ‖B‖²` and `∑_k s_k² = ‖B‖_F²`.
-/

namespace QAlgLib.MATCONC3

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The law of a vector of independent standard Gaussians indexed by `κ`. -/
abbrev gaussVec (κ : Type*) [Fintype κ] : Measure (κ → ℝ) :=
  Measure.pi fun _ : κ => gaussianReal 0 1

variable {κ : Type*} [Fintype κ]

/-! ## The normal moment generating function -/

lemma exp_sum_mul_eq_prod (c g : κ → ℝ) :
    Real.exp (∑ j, c j * g j) = ∏ j, Real.exp (c j * g j) := Real.exp_sum _ _

lemma integrable_exp_sum_gauss (c : κ → ℝ) :
    Integrable (fun g : κ → ℝ => Real.exp (∑ j, c j * g j)) (gaussVec κ) := by
  simp_rw [exp_sum_mul_eq_prod]
  exact Integrable.fintype_prod (f := fun j x => Real.exp (c j * x)) fun j =>
    integrable_exp_mul_gaussianReal (c j)

/-- **The normal moment generating function** (`RV13`, Step 3): `E exp(∑_j c_j g_j) = exp(∑_j c_j²/2)`. -/
lemma integral_exp_sum_gauss (c : κ → ℝ) :
    ∫ g, Real.exp (∑ j, c j * g j) ∂(gaussVec κ) = Real.exp (∑ j, c j ^ 2 / 2) := by
  simp_rw [exp_sum_mul_eq_prod]
  rw [integral_fintype_prod_eq_prod (f := fun j (x : ℝ) => Real.exp (c j * x)), Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (c j)
  simp only [mgf, id] at h
  rw [h]
  congr 1
  push_cast
  ring

/-! ## The χ² moment generating function -/

lemma gaussianPDFReal_zero_one_mul_exp (a x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (a * x ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * x ^ 2) := by
  rw [gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma integrable_exp_mul_sq_gauss {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (a * x ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp_rw [toReal_gaussianPDF, smul_eq_mul, gaussianPDFReal_zero_one_mul_exp]
  exact (integrable_exp_neg_mul_sq (by linarith)).const_mul _

/-- **The χ² moment generating function** (`RV13`, Step 4): `E exp(a g²) = (1 − 2a)^{−1/2}` for
`a < 1/2`. -/
lemma integral_exp_mul_sq_gauss {a : ℝ} (ha : a < 1 / 2) :
    ∫ x, Real.exp (a * x ^ 2) ∂(gaussianReal 0 1) = (Real.sqrt (1 - 2 * a))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, gaussianPDFReal_zero_one_mul_exp]
  rw [integral_const_mul, integral_gaussian]
  have hb : 0 < 1 / 2 - a := by linarith
  have h2 : 0 < 1 - 2 * a := by linarith
  rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.2 (by positivity))]
  congr 1
  field_simp

/-! ## The numeric inequality -/

/-- `e^{−2z} ≤ 1 − z` for `0 ≤ z ≤ 1/2`: `exp` lies below its chord on `[−1, 0]`, and `e^{−1} ≤ 1/2`. -/
lemma exp_neg_two_mul_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) : Real.exp (-(2 * z)) ≤ 1 - z := by
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (show (0 : ℝ) ≤ 1 - 2 * z by linarith) (show (0 : ℝ) ≤ 2 * z by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  have he : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have e1 : 2 * z * -1 = -(2 * z) := by ring
  rw [e1] at hc
  nlinarith

/-- `(1 − z)^{−1/2} ≤ e^z` for `0 ≤ z ≤ 1/2` (`RV13`, Step 4, stated there without proof). -/
lemma inv_sqrt_one_sub_le_exp {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) :
    (Real.sqrt (1 - z))⁻¹ ≤ Real.exp z := by
  have h := exp_neg_two_mul_le h0 h1
  have hpos : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.2 (by linarith)
  rw [inv_le_comm₀ hpos (Real.exp_pos z), ← Real.exp_neg]
  have e : Real.exp (-z) = Real.sqrt (Real.exp (-(2 * z))) := by
    rw [show -(2 * z) = -z + -z by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [e]
  exact Real.sqrt_le_sqrt h

/-! ## Rotation invariance and the Gaussian chaos -/

variable [DecidableEq κ]

/-- `‖Bg‖² = ∑_i (∑_j B_ij g_j)²`. -/
def quad (B : Matrix κ κ ℝ) (g : κ → ℝ) : ℝ := ∑ i, (∑ j, B i j * g j) ^ 2

omit [DecidableEq κ] in
lemma quad_eq_dotProduct (B : Matrix κ κ ℝ) (g : κ → ℝ) :
    quad B g = g ⬝ᵥ ((Bᴴ * B) *ᵥ g) := by
  have h1 : quad B g = (B *ᵥ g) ⬝ᵥ (B *ᵥ g) := by
    simp only [quad, dotProduct, mulVec, sq]
  rw [h1, conjTranspose_eq_transpose_of_trivial, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, dotProduct_comm]

/-- **Rotation invariance** (`RV13`, Step 4): written in the orthonormal eigenvector basis `b` of
`BᴴB`, with eigenvalues `s_k`, the Gaussian vector is `∑_k h_k b_k` with independent standard `h_k`,
and `‖B ∑_k h_k b_k‖² = ∑_k s_k h_k²`. -/
lemma quad_eigenbasis (B : Matrix κ κ ℝ) (hM : (Bᴴ * B).IsHermitian) (h : κ → ℝ) :
    quad B (ofLp (∑ k, h k • hM.eigenvectorBasis k)) = ∑ k, hM.eigenvalues k * h k ^ 2 := by
  have horth : ∀ k l, ofLp (hM.eigenvectorBasis k) ⬝ᵥ ofLp (hM.eigenvectorBasis l) =
      if k = l then 1 else 0 := by
    intro k l
    have := (orthonormal_iff_ite.1 hM.eigenvectorBasis.orthonormal) k l
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [dotProduct_comm] using this
  rw [quad_eq_dotProduct, ofLp_sum]
  simp only [ofLp_smul]
  rw [mulVec_sum]
  simp only [mulVec_smul, hM.mulVec_eigenvectorBasis]
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_dotProduct, dotProduct_sum]
  simp only [dotProduct_smul, horth, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

omit [DecidableEq κ] in
lemma continuous_exp_quad (B : Matrix κ κ ℝ) (θ : ℝ) :
    Continuous fun x : EuclideanSpace ℝ κ => Real.exp (θ * quad B (ofLp x)) := by
  unfold quad
  fun_prop

/-- The eigenvalues of `BᴴB` lie in `[0, ‖B‖²]`. -/
lemma eigenvalues_conjTranspose_mul_self_le (B : Matrix κ κ ℝ) (hM : (Bᴴ * B).IsHermitian)
    (k : κ) : 0 ≤ hM.eigenvalues k ∧ hM.eigenvalues k ≤ ‖B‖ ^ 2 := by
  have : Nonempty κ := ⟨k⟩
  refine ⟨(posSemidef_conjTranspose_mul_self B).eigenvalues_nonneg k, ?_⟩
  have h := spectrum.norm_le_norm_of_mem (hM.eigenvalues_mem_spectrum_real k)
  rw [l2_opNorm_conjTranspose_mul_self, Real.norm_eq_abs] at h
  rw [sq]
  exact (le_abs_self _).trans h

/-- `∑_k s_k = tr(BᴴB) = ‖B‖_F²`. -/
lemma sum_eigenvalues_conjTranspose_mul_self (B : Matrix κ κ ℝ) (hM : (Bᴴ * B).IsHermitian) :
    ∑ k, hM.eigenvalues k = MATCONC2.frobSq B := by
  have h := hM.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at h
  rw [← h, MATCONC2.frobSq, trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_apply, sq]

omit [DecidableEq κ] in
lemma exp_mul_sum_eq_prod (θ : ℝ) (s h : κ → ℝ) :
    Real.exp (θ * ∑ k, s k * h k ^ 2) = ∏ k, Real.exp ((θ * s k) * h k ^ 2) := by
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_congr rfl fun k _ => by ring_nf

/-- `E exp(θ ‖Bg‖²) = E exp(θ ∑_k s_k h_k²)`, by rotation invariance. -/
lemma integral_exp_quad_eq (B : Matrix κ κ ℝ) (hM : (Bᴴ * B).IsHermitian) (θ : ℝ) :
    ∫ g, Real.exp (θ * quad B g) ∂(gaussVec κ) =
      ∫ h, Real.exp (θ * ∑ k, hM.eigenvalues k * h k ^ 2) ∂(gaussVec κ) := by
  have hF := continuous_exp_quad B θ
  have h1 : ∫ g, Real.exp (θ * quad B g) ∂(gaussVec κ) =
      ∫ x, Real.exp (θ * quad B (ofLp x)) ∂(stdGaussian (EuclideanSpace ℝ κ)) := by
    rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) hF.aestronglyMeasurable]
  rw [h1, stdGaussian_eq_map_pi_orthonormalBasis hM.eigenvectorBasis,
    integral_map (Finset.measurable_sum _ fun k _ => by fun_prop).aemeasurable
    hF.aestronglyMeasurable]
  simp_rw [quad_eigenbasis B hM]

lemma integrable_exp_quad (B : Matrix κ κ ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (hB : θ * ‖B‖ ^ 2 ≤ 1 / 4) :
    Integrable (fun g => Real.exp (θ * quad B g)) (gaussVec κ) := by
  have hM := isHermitian_conjTranspose_mul_self B
  have hs : ∀ k, θ * hM.eigenvalues k < 1 / 2 := fun k => by
    have := mul_le_mul_of_nonneg_left (eigenvalues_conjTranspose_mul_self_le B hM k).2 hθ
    linarith
  have hprod : Integrable (fun h : κ → ℝ => Real.exp (θ * ∑ k, hM.eigenvalues k * h k ^ 2))
      (gaussVec κ) := by
    simp_rw [exp_mul_sum_eq_prod]
    exact Integrable.fintype_prod (f := fun k x => Real.exp ((θ * hM.eigenvalues k) * x ^ 2))
      fun k => integrable_exp_mul_sq_gauss (hs k)
  have hF := continuous_exp_quad B θ
  have h1 : Integrable (fun x : EuclideanSpace ℝ κ => Real.exp (θ * quad B (ofLp x)))
      (stdGaussian (EuclideanSpace ℝ κ)) := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis hM.eigenvectorBasis,
      integrable_map_measure hF.aestronglyMeasurable
      (Finset.measurable_sum _ fun k _ => by fun_prop).aemeasurable]
    have e : (fun x : EuclideanSpace ℝ κ => Real.exp (θ * quad B (ofLp x))) ∘
        (fun h : κ → ℝ => ∑ k, h k • hM.eigenvectorBasis k) =
          fun h => Real.exp (θ * ∑ k, hM.eigenvalues k * h k ^ 2) := by
      funext h
      simp only [Function.comp_apply]
      rw [quad_eigenbasis B hM]
    rw [e]
    exact hprod
  rw [← map_pi_eq_stdGaussian, integrable_map_measure hF.aestronglyMeasurable (by fun_prop)] at h1
  exact h1

/-- **The Gaussian chaos bound** (`RV13`, Step 4): if `0 ≤ θ` and `θ‖B‖² ≤ 1/4`, then
`E exp(θ‖Bg‖²) = ∏_k (1 − 2θs_k)^{−1/2} ≤ ∏_k e^{2θs_k} = exp(2θ‖B‖_F²)`. -/
theorem integral_exp_quad_le (B : Matrix κ κ ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (hB : θ * ‖B‖ ^ 2 ≤ 1 / 4) :
    ∫ g, Real.exp (θ * quad B g) ∂(gaussVec κ) ≤ Real.exp (2 * θ * MATCONC2.frobSq B) := by
  have hM := isHermitian_conjTranspose_mul_self B
  have hs : ∀ k, 0 ≤ θ * hM.eigenvalues k ∧ θ * hM.eigenvalues k ≤ 1 / 4 := fun k => by
    have h := eigenvalues_conjTranspose_mul_self_le B hM k
    exact ⟨mul_nonneg hθ h.1, (mul_le_mul_of_nonneg_left h.2 hθ).trans hB⟩
  rw [integral_exp_quad_eq B hM]
  simp_rw [exp_mul_sum_eq_prod]
  rw [integral_fintype_prod_eq_prod
      (f := fun k (x : ℝ) => Real.exp ((θ * hM.eigenvalues k) * x ^ 2)),
    ← sum_eigenvalues_conjTranspose_mul_self B hM, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun k _ => integral_nonneg fun _ => (Real.exp_pos _).le)
    fun k _ => ?_
  rw [integral_exp_mul_sq_gauss (by linarith [(hs k).2])]
  have h := inv_sqrt_one_sub_le_exp (z := 2 * (θ * hM.eigenvalues k)) (by linarith [(hs k).1])
    (by linarith [(hs k).2])
  calc (Real.sqrt (1 - 2 * (θ * hM.eigenvalues k)))⁻¹ ≤ Real.exp (2 * (θ * hM.eigenvalues k)) := h
    _ = Real.exp (2 * θ * hM.eigenvalues k) := by ring_nf

end

end QAlgLib.MATCONC3
