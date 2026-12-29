import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import QAlgLib.QDRIFT.Basic
import QAlgLib.MATCONC2.Scalar

/-!
# LIUQDRIFT: the two bounds on `e^{iX}` (Chen–Huang–Kueng–Tropp, Fact 3.4)

`CHKT20`: Chen, Huang, Kueng and Tropp, arXiv:2008.11751. The bias bound of their Proposition 3.2
(App. B.1.b), which `Liu26` (arXiv:2610.18589v1, App. A1, p. 13) cites for Lemma 4, uses, for
Hermitian `X`,
`‖e^{iX} − I‖ ≤ ‖X‖` and `‖e^{iX} − I − iX‖ ≤ ‖X‖²/2` (their Fact 3.4, stated without proof).
Both follow from the scalar bounds `|e^{ix} − 1| ≤ |x|` (Mathlib) and `|e^{ix} − 1 − ix| ≤ x²/2`
(proved here) by the continuous functional calculus: the spectrum of `X` is real and lies in
`[−‖X‖, ‖X‖]` (the pattern of item CTDTWALK's `norm_aeval_sub_exp_le`). These are routine local
steps (`ITEM.md`).
-/

namespace QAlgLib.LIUQDRIFT

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## The scalar bound -/

/-- `2 − 2 cos x − 2x sin x + x² ≤ x⁴/4`, the square of the scalar bound below: the difference
vanishes at `0`, is even, and has derivative `x(x² − 2 + 2 cos x) ≥ 0` for `x ≥ 0`. -/
lemma sq_bound_aux (x : ℝ) : 2 - 2 * Real.cos x - 2 * x * Real.sin x + x ^ 2 ≤ x ^ 4 / 4 := by
  have key : ∀ y : ℝ, 0 ≤ y →
      0 ≤ y ^ 4 / 4 - (2 - 2 * Real.cos y - 2 * y * Real.sin y + y ^ 2) := by
    intro y hy
    refine MATCONC2.nonneg_of_hasDerivAt
      (f := fun y => y ^ 4 / 4 - (2 - 2 * Real.cos y - 2 * y * Real.sin y + y ^ 2))
      (f' := fun t => t ^ 3 + 2 * t * Real.cos t - 2 * t) (fun t _ => ?_) (by simp)
      (fun t ht => ?_) hy
    · have h1 := (hasDerivAt_pow 4 t).div_const 4
      have h2 := (Real.hasDerivAt_cos t).const_mul 2
      have h3 := ((hasDerivAt_id t).const_mul 2).mul (Real.hasDerivAt_sin t)
      have h4 := hasDerivAt_pow 2 t
      have h := h1.sub ((((hasDerivAt_const t (2 : ℝ)).sub h2).sub h3).add h4)
      convert h using 1
      · funext y
        simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id]
      · simp only [id]
        norm_num
        ring
    · have hc := Real.one_sub_sq_div_two_le_cos (x := t)
      have h0 : 0 ≤ t ^ 2 + 2 * Real.cos t - 2 := by linarith
      have : t ^ 3 + 2 * t * Real.cos t - 2 * t = t * (t ^ 2 + 2 * Real.cos t - 2) := by ring
      rw [this]
      exact mul_nonneg ht.le h0
  rcases le_total 0 x with hx | hx
  · linarith [key x hx]
  · have h := key (-x) (by linarith)
    rw [Real.cos_neg, Real.sin_neg] at h
    have e1 : (-x) ^ 4 = x ^ 4 := by ring
    have e2 : (-x) ^ 2 = x ^ 2 := by ring
    have e3 : 2 * -x * -Real.sin x = 2 * x * Real.sin x := by ring
    rw [e1, e2, e3] at h
    linarith

/-- **`|e^{ix} − 1 − ix| ≤ x²/2`** for real `x`. -/
lemma norm_exp_I_mul_sub_one_sub_le (x : ℝ) :
    ‖Complex.exp (Complex.I * x) - 1 - Complex.I * x‖ ≤ x ^ 2 / 2 := by
  have e : Complex.exp (Complex.I * x) - 1 - Complex.I * x =
      ⟨Real.cos x - 1, Real.sin x - x⟩ := by
    rw [mul_comm Complex.I]
    apply Complex.ext
    · simp [Complex.exp_ofReal_mul_I_re]
    · simp [Complex.exp_ofReal_mul_I_im]
  rw [e]
  have hsq : ‖(⟨Real.cos x - 1, Real.sin x - x⟩ : ℂ)‖ ^ 2 ≤ (x ^ 2 / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]
    have h1 := sq_bound_aux x
    have h2 := Real.cos_sq_add_sin_sq x
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-! ## The matrix bounds -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `‖f(X)‖ ≤ B` for Hermitian `X` when `|f(l)| ≤ B` for real `l` with `|l| ≤ ‖X‖`. -/
lemma norm_cfc_le_of_real [Nonempty ι] {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (f : ℂ → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ l : ℝ, |l| ≤ ‖X‖ → ‖f l‖ ≤ B) : ‖cfc f X‖ ≤ B := by
  have hsa : IsSelfAdjoint X := hX.isSelfAdjoint
  have : IsStarNormal X := hsa.isStarNormal
  refine norm_cfc_le hB fun x hx => ?_
  have hre := hsa.mem_spectrum_eq_re hx
  have hnorm := spectrum.norm_le_norm_of_mem hx
  rw [hre] at hnorm ⊢
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact h x.re hnorm

/-- `e^{iX} = f(X)` with `f(z) = e^{iz}`, for Hermitian `X`. -/
lemma exp_I_smul_eq_cfc {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    NormedSpace.exp (Complex.I • X) = cfc (fun z => Complex.exp (Complex.I * z)) X := by
  have hsa : IsSelfAdjoint X := hX.isSelfAdjoint
  have : IsStarNormal X := hsa.isStarNormal
  have hn : IsStarNormal (Complex.I • X) :=
    ⟨by rw [star_smul, hsa.star_eq]; exact ((Commute.refl X).smul_left _).smul_right _⟩
  rw [← CFC.complex_exp_eq_normedSpace_exp (ha := hn), ← cfc_comp_smul Complex.I Complex.exp X]
  simp only [smul_eq_mul]

/-- **`CHKT20` Fact 3.4, first bound**: `‖e^{iX} − I‖ ≤ ‖X‖` for Hermitian `X`. -/
lemma norm_exp_I_smul_sub_one_le [Nonempty ι] {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    ‖NormedSpace.exp (Complex.I • X) - 1‖ ≤ ‖X‖ := by
  have hsa : IsSelfAdjoint X := hX.isSelfAdjoint
  have : IsStarNormal X := hsa.isStarNormal
  rw [exp_I_smul_eq_cfc hX, ← cfc_const_one ℂ X,
    ← cfc_sub (fun z => Complex.exp (Complex.I * z)) (fun _ => (1 : ℂ)) X]
  refine norm_cfc_le_of_real hX _ (norm_nonneg _) fun l hl => ?_
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := l)
  rw [Real.norm_eq_abs] at h
  exact h.trans hl

/-- **`CHKT20` Fact 3.4, second bound**: `‖e^{iX} − I − iX‖ ≤ ‖X‖²/2` for Hermitian `X`. -/
lemma norm_exp_I_smul_sub_one_sub_le [Nonempty ι] {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    ‖NormedSpace.exp (Complex.I • X) - 1 - Complex.I • X‖ ≤ ‖X‖ ^ 2 / 2 := by
  have hsa : IsSelfAdjoint X := hX.isSelfAdjoint
  have : IsStarNormal X := hsa.isStarNormal
  rw [exp_I_smul_eq_cfc hX, ← cfc_const_one ℂ X, ← cfc_const_mul_id Complex.I X,
    ← cfc_sub (fun z => Complex.exp (Complex.I * z)) (fun _ => (1 : ℂ)) X,
    ← cfc_sub (fun z => Complex.exp (Complex.I * z) - 1) (fun z => Complex.I * z) X]
  refine norm_cfc_le_of_real hX _ (by positivity) fun l hl => ?_
  refine (norm_exp_I_mul_sub_one_sub_le l).trans ?_
  have h0 : 0 ≤ |l| := abs_nonneg l
  have : l ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ h0 hl 2
  linarith

/-- `‖e^{isK}‖ ≤ 1` for Hermitian `K` (item DUHAMEL's `norm_evol_le_one`). -/
lemma norm_expI_le_one {K : Matrix ι ι ℂ} (hK : K.IsHermitian) (s : ℝ) : ‖QDRIFT.expI K s‖ ≤ 1 := by
  rw [QDRIFT.expI_eq_evol]
  exact DUHAMEL.norm_evol_le_one hK _

/-- `e^{isK} = e^{iX}` with `X = sK`. -/
lemma expI_eq_exp_I_smul (K : Matrix ι ι ℂ) (s : ℝ) :
    QDRIFT.expI K s = NormedSpace.exp (Complex.I • (s • K)) := by
  unfold QDRIFT.expI
  congr 1
  rw [mul_smul, ← Complex.coe_smul]

/-- `sK` is Hermitian for Hermitian `K` and real `s`. -/
lemma isHermitian_real_smul {K : Matrix ι ι ℂ} (hK : K.IsHermitian) (s : ℝ) : (s • K).IsHermitian := by
  rw [← Complex.coe_smul]
  exact IsSelfAdjoint.smul (Complex.conj_ofReal s) hK

end

end QAlgLib.LIUQDRIFT
