import QCertBench.SCHROD.Statement
import QCertBench.ADVPOS.Basic
import QCertBench.DFT.Basic
import QCertBench.LCHS.Bounds

/-!
# SCHROD: matrices on vectors, the exponential on eigenvectors, expansions in an eigenbasis

* `mv` facts: `mv_eq`, `mv_apply`, `mv_mul`, `mv_one`, `mv_smul_mat`, `mv_neg`, and the derivative of
  `t ↦ F(t) x` from that of `F` (`hasDerivAt_mv`).
* On an eigenvector `A v = μ v`, `e^A v = e^μ v` (`mv_exp_eigen`, from the exponential series).
* In an orthonormal eigenbasis `(v, λ)` of `H`: `e^{−tH}v_a = e^{−λ_a t}v_a` (`expPath_eigen`),
  `e^{−itηH}v_a = e^{−itηλ_a}v_a` (`evol_eigen`), and the expansions of `u(t)` and `w(t, p)`
  (`heatSol_eq_sum`, `warp_eq_sum`).
* Vectors in an orthonormal basis are equal exactly when their coefficients are
  (`inner_sum_smul`, `sum_smul_eq_iff`).
-/

namespace QCertBench.SCHROD

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

section General

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A matrix acts on a vector by `mulVec`. -/
theorem mv_eq (A : Matrix κ κ ℂ) (x : EuclideanSpace ℂ κ) :
    mv A x = WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) :=
  Matrix.toEuclideanCLM_toLp A (WithLp.ofLp x)

theorem mv_apply (A : Matrix κ κ ℂ) (x : EuclideanSpace ℂ κ) (i : κ) :
    mv A x i = ∑ j, A i j * x j := by
  rw [mv_eq]
  rfl

theorem mv_mul (A B : Matrix κ κ ℂ) (x : EuclideanSpace ℂ κ) : mv (A * B) x = mv A (mv B x) := by
  rw [mv, map_mul]
  rfl

theorem mv_one (x : EuclideanSpace ℂ κ) : mv (1 : Matrix κ κ ℂ) x = x := by
  rw [mv, map_one]
  rfl

theorem mv_smul_mat (c : ℂ) (A : Matrix κ κ ℂ) (x : EuclideanSpace ℂ κ) :
    mv (c • A) x = c • mv A x := by
  rw [mv, map_smul]
  rfl

theorem mv_neg (A : Matrix κ κ ℂ) (x : EuclideanSpace ℂ κ) : mv (-A) x = -mv A x := by
  rw [mv, map_neg]
  rfl

theorem mv_real_smul_mat (r : ℝ) (A : Matrix κ κ ℂ) (x : EuclideanSpace ℂ κ) :
    mv (r • A) x = ((r : ℝ) : ℂ) • mv A x := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), mv_smul_mat]
  rfl

/-- The derivative of `t ↦ F(t) x`. -/
theorem hasDerivAt_mv {F : ℝ → Matrix κ κ ℂ} {F' : Matrix κ κ ℂ} {t : ℝ} (h : HasDerivAt F F' t)
    (x : EuclideanSpace ℂ κ) : HasDerivAt (fun s => mv (F s) x) (mv F' x) t := by
  have h' := (LCHS.applyCLM x).hasFDerivAt.comp_hasDerivAt t h
  exact h'

/-- On an eigenvector, `A^n v = μ^n v`. -/
theorem mv_pow_eigen {A : Matrix κ κ ℂ} {v : EuclideanSpace ℂ κ} {μ : ℂ} (h : mv A v = μ • v)
    (n : ℕ) : mv (A ^ n) v = μ ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mv_mul, h, map_smul, ih, smul_smul, pow_succ, mul_comm]

/-- On an eigenvector, `e^A v = e^μ v`: the exponential series term by term. -/
theorem mv_exp_eigen {A : Matrix κ κ ℂ} {v : EuclideanSpace ℂ κ} {μ : ℂ} (h : mv A v = μ • v) :
    mv (NormedSpace.exp A) v = Complex.exp μ • v := by
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map (LCHS.applyCLM v) (LCHS.applyCLM v).continuous
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) μ).smul_const v
  rw [← congrFun Complex.exp_eq_exp_ℂ μ] at h2
  refine h1.unique ?_
  convert h2 using 1
  funext n
  simp only [Function.comp_apply, LCHS.applyCLM_apply, mv_smul_mat, mv_pow_eigen h n, smul_smul,
    smul_eq_mul]

end General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Expansions in an orthonormal basis -/

/-- `⟨v_b, ∑_a d_a v_a⟩ = d_b`. -/
theorem inner_sum_smul (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (d : ι → ℂ) (b : ι) :
    ⟪v b, ∑ a, d a • v a⟫_ℂ = d b := by
  rw [inner_sum]
  simp_rw [inner_smul_right, orthonormal_iff_ite.1 v.orthonormal b]
  simp

/-- Two expansions in an orthonormal basis are equal exactly when their coefficients are. -/
theorem sum_smul_eq_iff (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (d e : ι → ℂ) :
    ∑ a, d a • v a = ∑ a, e a • v a ↔ ∀ a, d a = e a := by
  constructor
  · intro h b
    rw [← inner_sum_smul v d b, h, inner_sum_smul]
  · intro h
    exact Finset.sum_congr rfl fun a _ => by rw [h a]

/-- `x = ∑_a ⟨v_a, x⟩ v_a`. -/
theorem sum_repr (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (x : EuclideanSpace ℂ ι) :
    ∑ a, ⟪v a, x⟫_ℂ • v a = x :=
  v.sum_repr' x

/-! ## The exponentials on the eigenbasis -/

variable {H : Matrix ι ι ℂ} {v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {lam : ι → ℝ}

/-- `e^{−tH}v_a = e^{−λ_a t}v_a`. -/
theorem expPath_eigen (hv : IsEigenbasis H v lam) (a : ι) (t : ℝ) :
    mv (TROTTER.expPath (-H) t) (v a) = ((Real.exp (-(lam a * t)) : ℝ) : ℂ) • v a := by
  have h : mv (t • -H) (v a) = (((-(lam a * t) : ℝ)) : ℂ) • v a := by
    rw [mv_real_smul_mat, mv_neg, hv a, smul_neg, smul_smul, ← neg_smul]
    congr 1
    push_cast
    ring
  rw [TROTTER.expPath, mv_exp_eigen h, Complex.ofReal_exp]

/-- `e^{−itηH}v_a = e^{−itηλ_a}v_a`, with item DUHAMEL's `evol (ηH) t = e^{−it(ηH)}`. -/
theorem evol_eigen (hv : IsEigenbasis H v lam) (a : ι) (η t : ℝ) :
    mv (DUHAMEL.evol (((η : ℝ) : ℂ) • H) t) (v a) =
      Complex.exp (-(Complex.I * ((t * η * lam a : ℝ) : ℂ))) • v a := by
  have h : mv (t • -(Complex.I • (((η : ℝ) : ℂ) • H))) (v a) =
      (-(Complex.I * ((t * η * lam a : ℝ) : ℂ))) • v a := by
    rw [mv_real_smul_mat, mv_neg, mv_smul_mat, mv_smul_mat, hv a, smul_smul, smul_smul, smul_neg,
      smul_smul, ← neg_smul]
    congr 1
    push_cast
    ring
  rw [DUHAMEL.evol, mv_exp_eigen h]

/-- `u(t) = ∑_a e^{−λ_a t}⟨v_a, u₀⟩ v_a`. -/
theorem heatSol_eq_sum (hv : IsEigenbasis H v lam) (u₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    heatSol H u₀ t = ∑ a, (((Real.exp (-(lam a * t)) : ℝ) : ℂ) * ⟪v a, u₀⟫_ℂ) • v a := by
  conv_lhs => rw [heatSol, ← sum_repr v u₀]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, expPath_eigen hv, smul_smul, mul_comm]

/-- `w(t, p) = ∑_a e^{−(p + λ_a t)}⟨v_a, u₀⟩ v_a`. -/
theorem warp_eq_sum (hv : IsEigenbasis H v lam) (u₀ : EuclideanSpace ℂ ι) (t p : ℝ) :
    warp H u₀ t p = ∑ a, (((Real.exp (-(p + lam a * t)) : ℝ) : ℂ) * ⟪v a, u₀⟫_ℂ) • v a := by
  rw [warp, heatSol_eq_sum hv, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add]

end

end QCertBench.SCHROD
