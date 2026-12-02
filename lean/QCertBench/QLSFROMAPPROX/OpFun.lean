import QCertBench.QLSFROMAPPROX.Statement
import QCertBench.ADIABATIC.Band
import QCertBench.CAUCHY.SanityDefs

/-!
# QLSFROMAPPROX: operator functions

Facts about `funOf hA g = g(A)` (item CAUCHY's `hermFun` at the real eigenvalues) used by Corollary 10 and the `1/x`
case: products, differences and linear combinations (`funOf_mul`, `funOf_sub`, `lcu_funOf`); the transfer of a
bound on the eigenvalues to the operator, above (`norm_funOf_apply_le`, from item ADIABATIC's `norm_hermFun_le`) and
below (`norm_le_norm_funOf_apply`, through `g(A)⁻¹ = (1/g)(A)`); and that the eigenvalues lie in the spectrum.
-/

namespace QCertBench.QLSFROMAPPROX

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- `‖Mv‖ ≤ ‖M‖‖v‖` for the `L²` operator norm. -/
lemma norm_toE_le (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM M]
  exact ContinuousLinearMap.le_opNorm _ _

lemma funOf_mul (hA : A.IsHermitian) (g g' : ℝ → ℂ) :
    funOf hA g * funOf hA g' = funOf hA fun x => g x * g' x :=
  CAUCHY.hermFun_mul hA _ _

lemma funOf_sub (hA : A.IsHermitian) (g g' : ℝ → ℂ) :
    funOf hA (fun x => g x - g' x) = funOf hA g - funOf hA g' :=
  CAUCHY.hermFun_sub hA (fun z => g z.re) (fun z => g' z.re)

lemma funOf_congr (hA : A.IsHermitian) {g g' : ℝ → ℂ} (h : ∀ j, g (hA.eigenvalues j) = g' (hA.eigenvalues j)) :
    funOf hA g = funOf hA g' :=
  CAUCHY.hermFun_congr hA fun j => by simp only [Complex.ofReal_re, h j]

lemma funOf_const_mul (hA : A.IsHermitian) (z : ℂ) (g : ℝ → ℂ) :
    funOf hA (fun x => z * g x) = z • funOf hA g := by
  rw [← funOf_mul hA (fun _ => z) g]
  change CAUCHY.hermFun hA (fun _ => z) * _ = _
  rw [CAUCHY.hermFun_const, smul_mul_assoc, one_mul]

/-- **`∑_i α_iT_i(A) = (∑_i α_iT_i)(A)`**. -/
lemma lcu_funOf {K : ℕ} (hA : A.IsHermitian) (α : Fin K → ℝ) (Tf : Fin K → ℝ → ℂ) :
    (∑ i, (α i : ℂ) • funOf hA (Tf i)) = funOf hA fun x => ∑ i, (α i : ℂ) * Tf i x := by
  rw [funOf, ADIABATIC.hermFun_sum hA Finset.univ (fun i z => (α i : ℂ) * Tf i z.re)]
  exact Finset.sum_congr rfl fun i _ => (funOf_const_mul hA _ _).symm

/-- **Upper transfer**: `|g| ≤ K` at the eigenvalues gives `‖g(A)v‖ ≤ K‖v‖`. -/
lemma norm_funOf_apply_le (hA : A.IsHermitian) (g : ℝ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ j, ‖g (hA.eigenvalues j)‖ ≤ K) (v : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (funOf hA g) v‖ ≤ K * ‖v‖ := by
  have hM : ‖funOf hA g‖ ≤ K :=
    ADIABATIC.norm_hermFun_le hA _ hK fun j => by simpa only [Complex.ofReal_re] using hg j
  exact (norm_toE_le _ v).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg v))

/-- **Lower transfer**: `|g| ≥ 1` at the eigenvalues gives `‖v‖ ≤ ‖g(A)v‖`, since `(1/g)(A)g(A) = I` and
`‖(1/g)(A)‖ ≤ 1`. -/
lemma norm_le_norm_funOf_apply (hA : A.IsHermitian) (g : ℝ → ℂ) (hg : ∀ j, 1 ≤ ‖g (hA.eigenvalues j)‖)
    (v : EuclideanSpace ℂ ι) :
    ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (funOf hA g) v‖ := by
  have hinv : funOf hA (fun x => (g x)⁻¹) * funOf hA g = 1 := by
    rw [funOf_mul, funOf_congr hA (g' := fun _ => 1) fun j => ?_]
    · exact CAUCHY.hermFun_one hA
    · have hne : g (hA.eigenvalues j) ≠ 0 := fun h => by
        have := hg j
        rw [h, norm_zero] at this
        exact absurd this (by norm_num)
      exact inv_mul_cancel₀ hne
  have hv : v = Matrix.toEuclideanCLM (𝕜 := ℂ) (funOf hA fun x => (g x)⁻¹)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (funOf hA g) v) := by
    rw [← mul_apply_eq_comp, ← map_mul, hinv, map_one, one_apply_eq_self]
  conv_lhs => rw [hv]
  refine (norm_funOf_apply_le hA _ zero_le_one (fun j => ?_) _).trans (le_of_eq (one_mul _))
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (hg j)

/-- The eigenvalues of a Hermitian matrix lie in its real spectrum. -/
lemma eigenvalue_mem_spectrum (hA : A.IsHermitian) (j : ι) : hA.eigenvalues j ∈ spectrum ℝ A :=
  hA.eigenvalues_mem_spectrum_real j

end

end QCertBench.QLSFROMAPPROX
