import QCertBench.DUHAMEL.Basic

/-!
# DUHAMEL: variation of constants, and Prop. 1.13

The route approved with the statement (`ITEM.md`, reading 9).
1. **Variation of constants** (`variation`): if `X` solves `i∂ₛX = HX + F` on `[0, T]`, then
   `d/ds (e^{isH} X(s)) = −i e^{isH} F(s)`, and the fundamental theorem of calculus on `[0, t]` gives
   `e^{itH} X(t) − X(0) = −i ∫₀ᵗ e^{isH} F(s) ds`.
2. **`U` is the free evolution** (`eq_evol_of_solvesOn`): with `F = 0` and `U(0) = I`,
   `e^{itH} U(t) = I`, so `U(t) = e^{−itH}`. This is the uniqueness LL's proof leaves implicit.
3. **(1.70)**: with `F = B` and `Ũ(0) = I`, multiplying by `e^{−itH}` gives
   `Ũ(t) = e^{−itH} − i ∫₀ᵗ e^{−i(t−s)H} B(s) ds`, and `e^{−i(t−s)H} = U(t − s)` by step 2.
4. **(1.71)**: `‖Ũ(t) − U(t)‖ = ‖∫₀ᵗ U(t − s) B(s) ds‖ ≤ ∫₀ᵗ ‖U(t − s)‖ ‖B(s)‖ ds ≤ ∫₀ᵗ ‖B(s)‖ ds`,
   since `‖e^{−irH}‖ ≤ 1` for Hermitian `H`.
-/

namespace QCertBench.DUHAMEL

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem intervalIntegrable_of_mem {F : ℝ → Matrix ι ι ℂ} {T t : ℝ}
    (hF : IntervalIntegrable F volume 0 T) (ht : t ∈ Icc 0 T) : IntervalIntegrable F volume 0 t :=
  hF.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))

/-- **Variation of constants.** If `X` solves `i∂ₛX = HX + F` on `[0, T]` and `F` is integrable
on `[0, T]`, then for `t ∈ [0, T]`, `e^{itH} X(t) − X(0) = −i ∫₀ᵗ e^{isH} F(s) ds`. -/
theorem variation {T : ℝ} {H : Matrix ι ι ℂ} {F X : ℝ → Matrix ι ι ℂ}
    (hX : SolvesOn T H F X) (hF : IntervalIntegrable F volume 0 T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    evol H (-t) * X t - X 0 = -(Complex.I • ∫ s in 0..t, evol H (-s) * F s) := by
  have hE : Continuous fun s : ℝ => evol H (-s) := (continuous_evol H).comp continuous_neg
  have hcont : ContinuousOn (fun s => evol H (-s) * X s) (Icc 0 t) := by
    have hXc : ContinuousOn X (Icc 0 T) := fun s hs => (hX s hs).continuousWithinAt
    exact hE.continuousOn.mul (hXc.mono (Icc_subset_Icc_right ht.2))
  have hderiv : ∀ s ∈ Ioo 0 t, HasDerivWithinAt (fun s => evol H (-s) * X s)
      (-(Complex.I • (evol H (-s) * F s))) (Ioi s) s := by
    intro s hs
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hXs := (hX s (Ioo_subset_Icc_self hsT)).hasDerivAt (Icc_mem_nhds hsT.1 hsT.2)
    have hEs : HasDerivAt (fun s => evol H (-s)) ((-1 : ℝ) • (-(Complex.I • H) * evol H (-s))) s :=
      (hasDerivAt_evol H (-s)).scomp s (hasDerivAt_neg s)
    have hc : H * evol H (-s) = evol H (-s) * H := (commute_evol H (-s)).eq
    convert (hEs.mul hXs).hasDerivWithinAt using 1
    simp only [neg_one_smul, neg_mul, neg_neg, smul_mul_assoc]
    rw [hc, Matrix.mul_assoc, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_add, smul_add]
    abel
  have hint : IntervalIntegrable (fun s => -(Complex.I • (evol H (-s) * F s))) volume 0 t :=
    (((intervalIntegrable_of_mem hF ht).continuousOn_mul hE.continuousOn).smul Complex.I).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont hderiv hint
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_smul] at h
  rw [h, neg_zero, evol_zero, Matrix.one_mul]

/-- A solution of `i∂ₜU = HU` on `[0, T]` with `U(0) = I` is `U(t) = e^{−itH}`. -/
theorem eq_evol_of_solvesOn {T : ℝ} {H : Matrix ι ι ℂ} {U : ℝ → Matrix ι ι ℂ}
    (hU : SolvesOn T H 0 U) (hU0 : U 0 = 1) {r : ℝ} (hr : r ∈ Icc 0 T) : U r = evol H r := by
  have h := variation hU intervalIntegrable_const hr
  simp only [Pi.zero_apply, Matrix.mul_zero, intervalIntegral.integral_zero, smul_zero, neg_zero,
    hU0, sub_eq_zero] at h
  calc U r = evol H r * (evol H (-r) * U r) := by rw [← Matrix.mul_assoc, evol_mul_neg, Matrix.one_mul]
    _ = evol H r := by rw [h, Matrix.mul_one]

/-- (1.70) with `U(t − s)` written as `e^{−i(t−s)H}`. -/
theorem eq170_evol {T : ℝ} {H : Matrix ι ι ℂ} {V B : ℝ → Matrix ι ι ℂ}
    (hV : SolvesOn T H B V) (hV0 : V 0 = 1) (hB : IntervalIntegrable B volume 0 T) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    V t = evol H t - Complex.I • ∫ s in 0..t, evol H (t - s) * B s := by
  have h := variation hV hB ht
  rw [hV0, sub_eq_iff_eq_add] at h
  have hpull : evol H t * ∫ s in 0..t, evol H (-s) * B s =
      ∫ s in 0..t, evol H (t - s) * B s := by
    have hi : IntervalIntegrable (fun s => evol H (-s) * B s) volume 0 t :=
      (intervalIntegrable_of_mem hB ht).continuousOn_mul
        ((continuous_evol H).comp continuous_neg).continuousOn
    rw [← ContinuousLinearMap.mul_apply' ℝ, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hi]
    congr 1
    ext1 s
    rw [ContinuousLinearMap.mul_apply', ← Matrix.mul_assoc, ← evol_add, sub_eq_add_neg]
  calc V t = evol H t * (evol H (-t) * V t) := by
        rw [← Matrix.mul_assoc, evol_mul_neg, Matrix.one_mul]
    _ = evol H t - Complex.I • ∫ s in 0..t, evol H (t - s) * B s := by
        rw [h, Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg, Matrix.mul_smul, hpull,
          neg_add_eq_sub]

/-- **LL Proposition 1.13**, Eqs. (1.70)–(1.71). -/
theorem prop113 (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop113 ι := by
  intro H U V B T hH hU hV hU0 hV0 hB t ht
  have hUe : ∀ s ∈ uIcc 0 t, U (t - s) = evol H (t - s) := by
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact eq_evol_of_solvesOn hU hU0 ⟨sub_nonneg.2 hs.2, (sub_le_self _ hs.1).trans ht.2⟩
  have hint : ∫ s in 0..t, U (t - s) * B s = ∫ s in 0..t, evol H (t - s) * B s :=
    intervalIntegral.integral_congr fun s hs => by simp only [hUe s hs]
  have h170 := eq170_evol hV hV0 hB ht
  rw [← eq_evol_of_solvesOn hU hU0 ht] at h170
  refine ⟨by rw [hint, h170], ?_⟩
  have hBt := intervalIntegrable_of_mem hB ht
  have hi : IntervalIntegrable (fun s => evol H (t - s) * B s) volume 0 t :=
    hBt.continuousOn_mul ((continuous_evol H).comp (continuous_sub_left t)).continuousOn
  rw [h170, sub_sub_cancel_left, norm_neg, norm_smul, Complex.norm_I, one_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
  refine intervalIntegral.integral_mono_on ht.1 hi.norm hBt.norm fun s _ => ?_
  calc ‖evol H (t - s) * B s‖ ≤ ‖evol H (t - s)‖ * ‖B s‖ := norm_mul_le _ _
    _ ≤ 1 * ‖B s‖ := by gcongr; exact norm_evol_le_one hH _
    _ = ‖B s‖ := one_mul _

end QCertBench.DUHAMEL
