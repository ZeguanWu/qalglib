import QCertBench.CTDTWALK.Statement
import QCertBench.WALKCHEB.Lemma15

/-!
# CTDTWALK: the walk of any isometry (Chi10 Theorem 1 and the algebra of Theorem 2)

For an isometry `T : ℂ^N → ℂ^K ⊗ ℂ^K` with `T†T = 1` and `T†ST = g`:
* `UT = iST` and `UST = i(2STg − T)` (Chi10 (9)–(10));
* Theorem 1 as its proof (11)–(13) gives it: for `g|λ⟩ = λ|λ⟩`, `|λ| < 1`, the vectors
  `(1 − e^{∓i arccos λ}S)T|λ⟩` have norm `√(2(1 − λ²))` and eigenvalues `μ_± = ±e^{±i arcsin λ}`;
* `(iU)^τ(1 + iS)T = T A_τ(g) + ST B_τ(g)` for polynomials `A_τ`, `B_τ` (`coef`), so that
  `T†((1 − iS)/√2)(iU)^τ((1 + iS)/√2)T = p_τ(g)` with `p_τ = ½[(1 − iX)A_τ + (X − i)B_τ]`
  (`simPoly`).
-/

namespace QCertBench.CTDTWALK

open Matrix Polynomial
open QCertBench.QUBITIZATION (mv mv_mul mv_smul inner_mv)
open QCertBench.WALKCHEB (mv_one mv_sub_mat mv_smul_mat norm_mv_of_isometry)
open scoped ComplexConjugate InnerProductSpace

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ## The swap -/

lemma swap_mul_self : swapOp κ * swapOp κ = 1 := by
  ext x y
  rw [mul_apply, Finset.sum_eq_single x.swap]
  · simp only [swapOp, of_apply, Prod.swap_swap, ite_true, one_mul, one_apply,
      Prod.swap_injective.eq_iff]
  · intro z _ hz
    have : x ≠ z.swap := fun h => hz (by rw [h, Prod.swap_swap])
    simp only [swapOp, of_apply, this, ite_false, zero_mul]
  · simp

omit [Fintype κ] in
lemma swap_conjTranspose : (swapOp κ)ᴴ = swapOp κ := by
  ext x y
  have : (y = x.swap) ↔ (x = y.swap) := by
    constructor <;> rintro rfl <;> simp
  simp only [conjTranspose_apply, swapOp, of_apply, this, apply_ite star, star_one, star_zero]

lemma norm_mv_swap (y : EuclideanSpace ℂ (κ × κ)) : ‖mv (swapOp κ) y‖ = ‖y‖ :=
  norm_mv_of_isometry (by rw [swap_conjTranspose, swap_mul_self]) y

/-! ## `U` on `T` and on `ST` -/

variable {T : Matrix (κ × κ) ι ℂ} {g : Matrix ι ι ℂ}

/-- Chi10 (9): `UT = iST`. -/
lemma walkU_mul_T (hT : Tᴴ * T = 1) : walkU T * T = Complex.I • (swapOp κ * T) := by
  rw [walkU, Matrix.smul_mul, Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc,
    hT, Matrix.mul_one, Matrix.one_mul, two_smul, add_sub_cancel_right]

omit [DecidableEq ι] in
/-- Chi10 (10): `UST = i(2STg − T)`. -/
lemma walkU_mul_ST (hS : Tᴴ * swapOp κ * T = g) :
    walkU T * (swapOp κ * T) = Complex.I • ((2 : ℂ) • (swapOp κ * (T * g)) - T) := by
  have h : T * Tᴴ * (swapOp κ * T) = T * g := by
    rw [← hS]; simp only [Matrix.mul_assoc]
  have hSS : swapOp κ * (swapOp κ * T) = T := by
    rw [← Matrix.mul_assoc, swap_mul_self, Matrix.one_mul]
  rw [walkU, Matrix.smul_mul, Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, h, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_smul, hSS]

/-! ## Theorem 1 -/

section Eigen

variable {l : ℝ} {x : EuclideanSpace ℂ ι}

omit [DecidableEq ι] in
lemma inner_T_ST (hS : Tᴴ * swapOp κ * T = g) (hx : ‖x‖ = 1) (hgx : mv g x = (l : ℂ) • x) :
    ⟪mv T x, mv (swapOp κ * T) x⟫_ℂ = l := by
  rw [inner_mv, ← mv_mul, ← Matrix.mul_assoc, hS, hgx, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hx]
  simp

omit [DecidableEq κ] in
lemma norm_T_x (hT : Tᴴ * T = 1) (hx : ‖x‖ = 1) : ‖mv T x‖ = 1 := by
  rw [norm_mv_of_isometry hT, hx]

lemma norm_ST_x (hT : Tᴴ * T = 1) (hx : ‖x‖ = 1) : ‖mv (swapOp κ * T) x‖ = 1 := by
  rw [mv_mul, norm_mv_swap, norm_mv_of_isometry hT, hx]

lemma mv_U_T (hT : Tᴴ * T = 1) : mv (walkU T) (mv T x) = Complex.I • mv (swapOp κ * T) x := by
  rw [← mv_mul, walkU_mul_T hT, mv_smul_mat]

omit [DecidableEq ι] in
lemma mv_U_ST (hS : Tᴴ * swapOp κ * T = g) (hgx : mv g x = (l : ℂ) • x) :
    mv (walkU T) (mv (swapOp κ * T) x) =
      Complex.I • ((2 * (l : ℂ)) • mv (swapOp κ * T) x - mv T x) := by
  rw [← mv_mul, walkU_mul_ST hS, mv_smul_mat, mv_sub_mat, mv_smul_mat, ← Matrix.mul_assoc,
    mv_mul (swapOp κ * T), hgx, mv_smul, smul_smul]

/-- The eigenvector computation (11)–(13), for a root `z` of `z² − 2λz + 1 = 0` with `|z| = 1` and
`Re z = λ`: `(1 − zS)T|λ⟩` has squared norm `2(1 − λ²)` and eigenvalue `iz`. -/
lemma eigen_gen (hT : Tᴴ * T = 1) (hS : Tᴴ * swapOp κ * T = g) (hx : ‖x‖ = 1)
    (hgx : mv g x = (l : ℂ) • x) {z : ℂ} (hz : z ^ 2 - 2 * l * z + 1 = 0) (hzn : ‖z‖ = 1) (hzr : z.re = l) :
    ‖mv T x - z • mv (swapOp κ * T) x‖ ^ 2 = 2 * (1 - l ^ 2) ∧
      mv (walkU T) (mv T x - z • mv (swapOp κ * T) x) =
        (Complex.I * z) • (mv T x - z • mv (swapOp κ * T) x) := by
  set a := mv T x
  set b := mv (swapOp κ * T) x
  refine ⟨?_, ?_⟩
  · rw [@norm_sub_sq ℂ, norm_smul, hzn, norm_T_x hT hx, norm_ST_x hT hx,
      inner_smul_right, inner_T_ST hS hx hgx]
    have : (z * (l : ℂ)).re = l * l := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hzr]; ring
    simp only [RCLike.re_to_complex, this]
    ring
  · have hU : mv (walkU T) (a - z • b) =
        (Complex.I * z) • a + (Complex.I - 2 * Complex.I * l * z) • b := by
      rw [QCertBench.QUBITIZATION.mv_sub, mv_smul, mv_U_T hT, mv_U_ST hS hgx]
      module
    rw [hU, show Complex.I - 2 * Complex.I * l * z = -(Complex.I * z) * z by
      linear_combination Complex.I * hz]
    module

end Eigen

/-- `√(1 − λ²)`. -/
lemma sq_sqrt_one_sub {l : ℝ} (hl : |l| < 1) : Real.sqrt (1 - l ^ 2) ^ 2 = 1 - l ^ 2 := by
  apply Real.sq_sqrt
  have : l ^ 2 < 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg l]
  linarith

lemma exp_arccos {l : ℝ} (hl : |l| < 1) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Complex.exp (-((σ : ℂ) * Complex.I * (Real.arccos l : ℂ))) =
      (l : ℂ) - (σ : ℂ) * (Real.sqrt (1 - l ^ 2) : ℂ) * Complex.I := by
  have h1 : -1 ≤ l := by linarith [neg_abs_le l]
  have h2 : l ≤ 1 := by linarith [le_abs_self l]
  rcases hσ with rfl | rfl
  · rw [show -(((1 : ℝ) : ℂ) * Complex.I * (Real.arccos l : ℂ)) = ((-Real.arccos l : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_arccos h1 h2, Real.sin_arccos]
    push_cast; ring
  · rw [show -(((-1 : ℝ) : ℂ) * Complex.I * (Real.arccos l : ℂ)) = ((Real.arccos l : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arccos h1 h2, Real.sin_arccos]
    push_cast; ring

lemma exp_arcsin {l : ℝ} (hl : |l| < 1) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Complex.exp ((σ : ℂ) * (Complex.I * (Real.arcsin l : ℂ))) =
      (Real.sqrt (1 - l ^ 2) : ℂ) + (σ : ℂ) * l * Complex.I := by
  have h1 : -1 ≤ l := by linarith [neg_abs_le l]
  have h2 : l ≤ 1 := by linarith [le_abs_self l]
  rw [show (σ : ℂ) * (Complex.I * (Real.arcsin l : ℂ)) = ((σ * Real.arcsin l : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rcases hσ with rfl | rfl
  · rw [one_mul, Real.cos_arcsin, Real.sin_arcsin h1 h2]; push_cast; ring
  · rw [neg_one_mul, Real.cos_neg, Real.sin_neg, Real.cos_arcsin, Real.sin_arcsin h1 h2]
    push_cast; ring

/-- **Chi10 Theorem 1** for any isometry with `T†T = 1`, `T†ST = g`, with the eigenvectors of the
proof (12). -/
theorem theorem1_abstract (hT : Tᴴ * T = 1) (hS : Tᴴ * swapOp κ * T = g) {l : ℝ} (hl : |l| < 1)
    {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (hgx : mv g x = (l : ℂ) • x) :
    (‖(((Real.sqrt (2 * (1 - l ^ 2)))⁻¹ : ℝ) : ℂ) • eigVec T l 1 x‖ = 1 ∧
      mv (walkU T) (eigVec T l 1 x) =
        Complex.exp (Complex.I * (Real.arcsin l : ℂ)) • eigVec T l 1 x) ∧
    (‖(((Real.sqrt (2 * (1 - l ^ 2)))⁻¹ : ℝ) : ℂ) • eigVec T l (-1) x‖ = 1 ∧
      mv (walkU T) (eigVec T l (-1) x) =
        -Complex.exp (-(Complex.I * (Real.arcsin l : ℂ))) • eigVec T l (-1) x) := by
  have hc := sq_sqrt_one_sub hl
  have hpos : 0 < 2 * (1 - l ^ 2) := by
    have : l ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg l]
    linarith
  -- the two roots
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ‖(((Real.sqrt (2 * (1 - l ^ 2)))⁻¹ : ℝ) : ℂ) • eigVec T l σ x‖ = 1 ∧
      mv (walkU T) (eigVec T l σ x) =
        (Complex.I * ((l : ℂ) - (σ : ℂ) * (Real.sqrt (1 - l ^ 2) : ℂ) * Complex.I)) •
          eigVec T l σ x := by
    intro σ hσ
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    set z : ℂ := (l : ℂ) - (σ : ℂ) * (Real.sqrt (1 - l ^ 2) : ℂ) * Complex.I with hz_def
    have hz : z ^ 2 - 2 * l * z + 1 = 0 := by
      have hc' : ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (l : ℂ) ^ 2 := by
        exact_mod_cast hc
      have hσ2' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      rw [hz_def]
      linear_combination ((σ : ℂ) ^ 2 * ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) ^ 2) * hI -
        ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) ^ 2 * hσ2' - hc'
    have hzr : z.re = l := by
      rw [hz_def]; simp
    have hzim : z.im = -(σ * Real.sqrt (1 - l ^ 2)) := by
      rw [hz_def]; simp
    have hzn : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hzr, hzim]
        linear_combination Real.sqrt (1 - l ^ 2) ^ 2 * hσ2 + hc
      exact (sq_eq_sq₀ (norm_nonneg z) zero_le_one).1 hsq
    have hE := eigen_gen hT hS hx hgx hz hzn hzr
    have hev : eigVec T l σ x = mv T x - z • mv (swapOp κ * T) x := by
      rw [eigVec, exp_arccos hl σ hσ]
    rw [hev]
    refine ⟨?_, hE.2⟩
    have hnv : ‖mv T x - z • mv (swapOp κ * T) x‖ = Real.sqrt (2 * (1 - l ^ 2)) := by
      rw [← hE.1, Real.sqrt_sq (norm_nonneg _)]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_pos (Real.sqrt_pos.2 hpos), hnv]
    exact inv_mul_cancel₀ (Real.sqrt_pos.2 hpos).ne'
  obtain ⟨h1n, h1e⟩ := key 1 (Or.inl rfl)
  obtain ⟨h2n, h2e⟩ := key (-1) (Or.inr rfl)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  refine ⟨⟨h1n, ?_⟩, ⟨h2n, ?_⟩⟩
  · rw [h1e, show Complex.I * (Real.arcsin l : ℂ) = ((1 : ℝ) : ℂ) * (Complex.I * (Real.arcsin l : ℂ))
      by push_cast; ring, exp_arcsin hl 1 (Or.inl rfl)]
    congr 1
    push_cast
    linear_combination (-((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ)) * hI
  · rw [h2e, show -(Complex.I * (Real.arcsin l : ℂ)) =
      ((-1 : ℝ) : ℂ) * (Complex.I * (Real.arcsin l : ℂ)) by push_cast; ring,
      exp_arcsin hl (-1) (Or.inr rfl)]
    congr 1
    push_cast
    linear_combination ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) * hI

end

end QCertBench.CTDTWALK
