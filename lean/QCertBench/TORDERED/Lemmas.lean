import QCertBench.TORDERED.Basic
import QCertBench.HYBRID.Basic

/-!
# TORDERED: CSTWZ Lemma 1, Lemma 3 (as proved) and Corollary 5.2

* **Lemma 1** (Teschl Thm 3.12): with `W = exp_T(∫₀^· H)` and its inverse `Y = adj H 0`,
  `(Y U)' = Y R` for a solution of `U' = HU + R`, so `U(t) = W(t)(U(0) + ∫₀ᵗ Y R)`, which is (11)
  because `W(t) Y(τ) = exp_T(∫_τ^t H)` (`texp_eq`). The formula solves the equation
  (`hasDerivAt_variationOfParameters`), and the difference of two solutions solves `D' = HD`,
  `D(0) = 0`, so it vanishes (`Linear.eqOn_of_solWithin`).
* **Lemma 3** (Teschl (3.83), (3.89) and the paragraph after (3.89)): `U = W · U(0)` is invertible
  (`W` has the inverse `Y`), `C¹` with `U' = HU`, and so `H = U'U⁻¹`.
* **Corollary 5.2** (Tran et al., arXiv:1808.05225v2, App. B, (B3)–(B7)): for anti-Hermitian
  generators the evolutions are unitary (`star_texp_mul_texp`; Tran et al. take this as given, and
  rule 4 asks for its proof). With `F = W_H† W_G`, `F' = W_H†(G − H)W_G`, so
  `‖W_G − W_H‖ = ‖W_H† W_G − I‖ = ‖∫ F'‖ ≤ |∫ ‖G − H‖|`.
-/

namespace QCertBench.TORDERED

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H R : ℝ → Matrix ι ι ℂ}

/-! ### Lemma 1 -/

/-- `∫₀ᵗ exp_T(∫_τ^t H) R(τ) dτ = W(t) ∫₀ᵗ Y(τ) R(τ) dτ`. -/
theorem integral_texp_mul (hH : Continuous H) (hR : Continuous R) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, texp H τ t * R τ = texp H 0 t * ∫ τ in (0 : ℝ)..t, adj H 0 τ * R τ := by
  have hi : IntervalIntegrable (fun τ => adj H 0 τ * R τ) volume 0 t :=
    ((continuous_adj hH 0).mul hR).intervalIntegrable 0 t
  have hpull : texp H 0 t * ∫ τ in (0 : ℝ)..t, adj H 0 τ * R τ =
      ∫ τ in (0 : ℝ)..t, texp H τ t * R τ := by
    rw [← ContinuousLinearMap.mul_apply' ℝ, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hi]
    congr 1
    ext1 τ
    rw [ContinuousLinearMap.mul_apply', texp_eq hH 0 τ t, Matrix.mul_assoc]
  exact hpull.symm

theorem variationOfParameters_eq (hH : Continuous H) (hR : Continuous R) (U₀ : Matrix ι ι ℂ)
    (t : ℝ) : variationOfParameters H R U₀ t =
      texp H 0 t * (U₀ + ∫ τ in (0 : ℝ)..t, adj H 0 τ * R τ) := by
  rw [variationOfParameters, integral_texp_mul hH hR, Matrix.mul_add]

theorem hasDerivAt_variationOfParameters (hH : Continuous H) (hR : Continuous R)
    (U₀ : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (variationOfParameters H R U₀) (H t * variationOfParameters H R U₀ t + R t) t := by
  have hI : HasDerivAt (fun t => ∫ τ in (0 : ℝ)..t, adj H 0 τ * R τ) (adj H 0 t * R t) t :=
    (((continuous_adj hH 0).mul hR).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hfun : variationOfParameters H R U₀ =
      fun t => texp H 0 t * (U₀ + ∫ τ in (0 : ℝ)..t, adj H 0 τ * R τ) :=
    funext (variationOfParameters_eq hH hR U₀)
  rw [hfun]
  have h := (hasDerivAt_texp hH 0 t).fun_mul (hI.const_add U₀)
  convert h using 1
  rw [← Matrix.mul_assoc (texp H 0 t) (adj H 0 t), texp_mul_adj hH, Matrix.one_mul,
    Matrix.mul_assoc]

theorem variationOfParameters_zero (hH : Continuous H) (hR : Continuous R) (U₀ : Matrix ι ι ℂ) :
    variationOfParameters H R U₀ 0 = U₀ := by
  rw [variationOfParameters_eq hH hR, texp_self hH, intervalIntegral.integral_same, add_zero,
    Matrix.one_mul]

/-- **CSTWZ Lemma 1** (Teschl Thm 3.12). -/
theorem lemma1 : Lemma1 ι := by
  intro H R hH hR U₀
  refine ⟨⟨variationOfParameters_zero hH hR U₀, hasDerivAt_variationOfParameters hH hR U₀⟩, ?_⟩
  · intro a b U h0 hU0 hU t ht
    set V := variationOfParameters H R U₀
    have hD : Linear.SolWithin (leftMul H) a b (fun t => U t - V t) := by
      intro u hu
      have h := (hU u hu).sub (hasDerivAt_variationOfParameters hH hR U₀ u).hasDerivWithinAt
      convert h using 1
      rw [leftMul_apply, Matrix.mul_sub]
      abel
    have hZ : Linear.SolWithin (leftMul H) a b (fun _ => (0 : Matrix ι ι ℂ)) := by
      intro u _
      simpa [leftMul_apply] using hasDerivWithinAt_const u (Icc a b) (0 : Matrix ι ι ℂ)
    have hD0 : U 0 - V 0 = 0 := by
      rw [hU0, sub_eq_zero]
      exact (variationOfParameters_zero hH hR U₀).symm
    have := Linear.eqOn_of_solWithin (continuous_leftMul hH) h0 hD hZ hD0 ht
    exact sub_eq_zero.1 this

/-! ### Lemma 3 -/

/-- **CSTWZ Lemma 3, as proved** (Teschl (3.83), (3.89) and the paragraph after (3.89)). -/
theorem lemma3 : Lemma3 ι := by
  intro U H hH hU0 hU
  have hUfun : U = fun τ => texp H 0 τ * U 0 := funext hU
  have hd : ∀ τ, HasDerivAt U (H τ * U τ) τ := by
    intro τ
    have h := (hasDerivAt_texp hH 0 τ).mul_const (U 0)
    rw [Matrix.mul_assoc, ← hU τ, ← hUfun] at h
    exact h
  have hunit : ∀ τ, IsUnit (U τ) := fun τ => by
    rw [hU τ]
    exact (isUnit_texp hH 0 τ).mul hU0
  have hcont : Continuous U := continuous_iff_continuousAt.2 fun τ => (hd τ).continuousAt
  refine ⟨hunit, ?_, fun τ => ?_⟩
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun τ => (hd τ).differentiableAt, ?_⟩
    have : deriv U = fun τ => H τ * U τ := funext fun τ => (hd τ).deriv
    rw [this]
    exact hH.mul hcont
  · rw [(hd τ).deriv, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hunit τ)), Matrix.mul_one]

/-! ### Corollary 5.2 -/

/-- For anti-Hermitian `H`, `exp_T(∫_s^t H)` is unitary: `(W†W)' = W†H†W + W†HW = 0`. -/
theorem star_texp_mul_texp (hH : Continuous H) (hanti : ∀ τ, (H τ)ᴴ = -H τ) (s t : ℝ) :
    star (texp H s t) * texp H s t = 1 := by
  have hd : ∀ u, HasDerivAt (fun u => star (texp H s u) * texp H s u) 0 u := by
    intro u
    have h := ((hasDerivAt_texp hH s u).star).fun_mul (hasDerivAt_texp hH s u)
    convert h using 1
    rw [star_mul, Matrix.star_eq_conjTranspose (H u), hanti u, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc, neg_add_cancel]
  rw [eq_of_hasDerivAt_zero hd t s, texp_self hH s, star_one, Matrix.one_mul]

theorem texp_mem_unitaryGroup (hH : Continuous H) (hanti : ∀ τ, (H τ)ᴴ = -H τ) (s t : ℝ) :
    texp H s t ∈ unitaryGroup ι ℂ :=
  (mem_unitaryGroup_iff').2 (star_texp_mul_texp hH hanti s t)

/-- `|∫_a^b f| ≤ |∫_a^b g|` for continuous `0 ≤ f ≤ g`, in either order of `a, b`. -/
theorem abs_integral_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h0 : ∀ u, 0 ≤ f u) (hfg : ∀ u, f u ≤ g u) (a b : ℝ) :
    |∫ u in a..b, f u| ≤ |∫ u in a..b, g u| := by
  have key : ∀ a b : ℝ, a ≤ b → |∫ u in a..b, f u| ≤ |∫ u in a..b, g u| := by
    intro a b hab
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hab fun u _ => h0 u),
      abs_of_nonneg (intervalIntegral.integral_nonneg hab fun u _ => (h0 u).trans (hfg u))]
    exact intervalIntegral.integral_mono_on hab (hf.intervalIntegrable a b)
      (hg.intervalIntegrable a b) fun u _ => hfg u
  rcases le_total a b with hab | hba
  · exact key a b hab
  · rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm b a, abs_neg, abs_neg]
    exact key b a hba

/-- **CSTWZ Corollary 5.2** (Tran et al. App. B). -/
theorem corollary5 : Corollary5 ι := by
  intro H G hH hG hHa hGa t₁ t₂
  have hWu : ∀ t, texp H t₁ t ∈ unitaryGroup ι ℂ := texp_mem_unitaryGroup hH hHa t₁
  have hVu : ∀ t, texp G t₁ t ∈ unitaryGroup ι ℂ := texp_mem_unitaryGroup hG hGa t₁
  -- `F = W_H† W_G` has `F' = W_H† (G − H) W_G`
  have hF : ∀ u, HasDerivAt (fun u => star (texp H t₁ u) * texp G t₁ u)
      (star (texp H t₁ u) * ((G u - H u) * texp G t₁ u)) u := by
    intro u
    have h := ((hasDerivAt_texp hH t₁ u).star).fun_mul (hasDerivAt_texp hG t₁ u)
    convert h using 1
    rw [star_mul, Matrix.star_eq_conjTranspose (H u), hHa u, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have hcont : Continuous fun u => star (texp H t₁ u) * ((G u - H u) * texp G t₁ u) :=
    (continuous_star.comp (continuous_texp hH t₁)).mul ((hG.sub hH).mul (continuous_texp hG t₁))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u)
    (hcont.intervalIntegrable t₁ t₂)
  have hF1 : star (texp H t₁ t₁) * texp G t₁ t₁ = 1 := by
    rw [texp_self hH, texp_self hG, star_one, Matrix.one_mul]
  rw [hF1] at hFTC
  -- `W_H − W_G = −W_H (W_H† W_G − I)`
  have hdiff : texp H t₁ t₂ - texp G t₁ t₂ =
      -(texp H t₁ t₂ * (star (texp H t₁ t₂) * texp G t₁ t₂ - 1)) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, (mem_unitaryGroup_iff).1 (hWu t₂), Matrix.one_mul,
      Matrix.mul_one, neg_sub]
  rw [hdiff, norm_neg, ← hFTC]
  have hpt : ∀ u, ‖star (texp H t₁ u) * ((G u - H u) * texp G t₁ u)‖ ≤ ‖H u - G u‖ := by
    intro u
    calc ‖star (texp H t₁ u) * ((G u - H u) * texp G t₁ u)‖
        ≤ ‖star (texp H t₁ u)‖ * (‖G u - H u‖ * ‖texp G t₁ u‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖G u - H u‖ * 1) := by
          gcongr
          · exact QCertBench.HYBRID.norm_le_one_of_mem_unitaryGroup ((mem_unitaryGroup_iff').2
              (by rw [star_star]; exact (mem_unitaryGroup_iff).1 (hWu u)))
          · exact QCertBench.HYBRID.norm_le_one_of_mem_unitaryGroup (hVu u)
      _ = ‖H u - G u‖ := by rw [one_mul, mul_one, norm_sub_rev]
  calc ‖texp H t₁ t₂ * ∫ u in t₁..t₂, star (texp H t₁ u) * ((G u - H u) * texp G t₁ u)‖
      ≤ ‖texp H t₁ t₂‖ * ‖∫ u in t₁..t₂, star (texp H t₁ u) * ((G u - H u) * texp G t₁ u)‖ :=
        norm_mul_le _ _
    _ ≤ 1 * ‖∫ u in t₁..t₂, star (texp H t₁ u) * ((G u - H u) * texp G t₁ u)‖ := by
        gcongr
        exact QCertBench.HYBRID.norm_le_one_of_mem_unitaryGroup (hWu t₂)
    _ = ‖∫ u in t₁..t₂, star (texp H t₁ u) * ((G u - H u) * texp G t₁ u)‖ := one_mul _
    _ ≤ |∫ u in t₁..t₂, ‖star (texp H t₁ u) * ((G u - H u) * texp G t₁ u)‖| :=
        intervalIntegral.norm_integral_le_abs_integral_norm
    _ ≤ |∫ u in t₁..t₂, ‖H u - G u‖| :=
        abs_integral_mono hcont.norm (hH.sub hG).norm (fun _ => norm_nonneg _) hpt t₁ t₂

end QCertBench.TORDERED
