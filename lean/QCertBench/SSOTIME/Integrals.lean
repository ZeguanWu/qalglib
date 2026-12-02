import QCertBench.SSOTIME.Uniform
import QCertBench.SSOHAM.Schedule

/-!
# SSOTIME: the integrals (30) and (34) (Supp. p. 7; issue SSO-8)

Proves `integrals : Integrals`.
* The change of variable `s = s(v)` with `∂_v s = √(Δ*(s)/2)` (item `SSOHAM`'s Eq. (18), `hasDerivAt_sNat`;
  `s(v_a) = 0`, `s(v_b) = 1`): Mathlib's `intervalIntegral.integral_comp_mul_deriv`, with
  `1/Δ = (√2/Δ^{3/2})·√(Δ/2)` and `1/√Δ = (√2/Δ)·√(Δ/2)`.
* The values by the fundamental theorem of calculus (`intervalIntegral.integral_eq_sub_of_hasDerivAt`), with the
  antiderivatives `√2 u/√Δ*(s)` of `√2/Δ*^{3/2}` and `√2 κ arctan(u/κ)` of `√2/Δ*`, `u = (1 + κ²)s − κ²`; both rest on
  `(1 + κ²)Δ*(s) − u²/κ² = 1`. Then `arctan(1/κ) + arctan κ = π/2` (`Real.arctan_inv_of_pos`).
-/

namespace QCertBench.SSOTIME

open MeasureTheory Set
open QCertBench.SSOHAM (gapStar sNat va vb)

noncomputable section

variable {κ : ℝ}

theorem continuous_gapStar (κ : ℝ) : Continuous (gapStar κ) := by
  show Continuous fun s : ℝ => (1 - s) ^ 2 + (s / κ) ^ 2
  fun_prop

theorem continuous_sNat (hκ : 0 < κ) : Continuous (sNat κ) :=
  continuous_iff_continuousAt.2 fun v => (SSOHAM.hasDerivAt_sNat hκ v).continuousAt

/-- `(1 + κ²)Δ*(s) − ((1 + κ²)s − κ²)²/κ² = 1`. -/
theorem gapStar_id (hκ : κ ≠ 0) (s : ℝ) :
    (1 + κ ^ 2) * gapStar κ s - ((1 + κ ^ 2) * s - κ ^ 2) ^ 2 / κ ^ 2 = 1 := by
  unfold gapStar
  field_simp
  ring

theorem hasDerivAt_gapStar (hκ : κ ≠ 0) (s : ℝ) :
    HasDerivAt (gapStar κ) (2 * ((1 + κ ^ 2) * s - κ ^ 2) / κ ^ 2) s := by
  have h := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).pow 2).add
    (((hasDerivAt_id' s).div_const κ).pow 2)
  convert h using 1
  · funext x
    rfl
  · norm_num
    field_simp
    ring

theorem rpow_three_halves {D : ℝ} (hD : 0 < D) : D ^ ((3 : ℝ) / 2) = D * Real.sqrt D := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hD, Real.rpow_one, Real.sqrt_eq_rpow]

/-! ## The change of variable -/

/-- `∫_{v_a}^{v_b} g(s(v)) ∂_v s(v) dv = ∫_0^1 g(s) ds`. -/
theorem integral_subst (hκ : 1 ≤ κ) (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ v in va κ..vb κ, g (sNat κ v) * Real.sqrt (gapStar κ (sNat κ v) / 2) = ∫ s in (0 : ℝ)..1, g s := by
  have hκ0 : 0 < κ := by linarith
  have hc : Continuous fun v => Real.sqrt (gapStar κ (sNat κ v) / 2) :=
    (((continuous_gapStar κ).comp (continuous_sNat hκ0)).div_const 2).sqrt
  have h := intervalIntegral.integral_comp_mul_deriv (a := va κ) (b := vb κ) (f := sNat κ)
    (f' := fun v => Real.sqrt (gapStar κ (sNat κ v) / 2)) (g := g)
    (fun v _ => SSOHAM.hasDerivAt_sNat hκ0 v) hc.continuousOn hg
  rw [SSOHAM.sNat_va hκ, SSOHAM.sNat_vb hκ] at h
  exact h

theorem inv_eq_subst1 {D : ℝ} (hD : 0 < D) :
    1 / D = Real.sqrt 2 / D ^ ((3 : ℝ) / 2) * Real.sqrt (D / 2) := by
  rw [rpow_three_halves hD]
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ D = r ^ 2 := ⟨Real.sqrt D, Real.sqrt_pos.2 hD, (Real.sq_sqrt hD.le).symm⟩
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hr.le]
  have h2 : 0 < Real.sqrt 2 := by positivity
  field_simp

theorem inv_sqrt_eq_subst2 {D : ℝ} (hD : 0 < D) :
    1 / Real.sqrt D = Real.sqrt 2 / D * Real.sqrt (D / 2) := by
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ D = r ^ 2 := ⟨Real.sqrt D, Real.sqrt_pos.2 hD, (Real.sq_sqrt hD.le).symm⟩
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hr.le]
  have h2 : 0 < Real.sqrt 2 := by positivity
  field_simp

/-! ## (30) -/

theorem hasDerivAt_F30 (hκ : 1 ≤ κ) (s : ℝ) :
    HasDerivAt (fun s => Real.sqrt 2 * (((1 + κ ^ 2) * s - κ ^ 2) / Real.sqrt (gapStar κ s)))
      (Real.sqrt 2 / gapStar κ s ^ ((3 : ℝ) / 2)) s := by
  have hκ0 : κ ≠ 0 := by positivity
  have hD := gapStar_pos hκ s
  have hu : HasDerivAt (fun s => (1 + κ ^ 2) * s - κ ^ 2) ((1 + κ ^ 2) * 1) s :=
    ((hasDerivAt_id' s).const_mul (1 + κ ^ 2)).sub_const (κ ^ 2)
  have hr := (hasDerivAt_gapStar hκ0 s).sqrt hD.ne'
  have hrne : Real.sqrt (gapStar κ s) ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  have h := (hu.div hr hrne).const_mul (Real.sqrt 2)
  convert h using 1
  rw [rpow_three_halves hD]
  have hid := gapStar_id hκ0 s
  have hr2 := Real.mul_self_sqrt hD.le
  have hrpos := Real.sqrt_pos.2 hD
  generalize Real.sqrt (gapStar κ s) = r at hr2 hrpos ⊢
  rw [← hr2] at hid ⊢
  symm
  trans Real.sqrt 2 * ((1 + κ ^ 2) * (r * r) - ((1 + κ ^ 2) * s - κ ^ 2) ^ 2 / κ ^ 2) / (r * r * r)
  · field_simp
  · rw [hid]
    ring

theorem integral30 (hκ : 1 ≤ κ) :
    ∫ s in (0 : ℝ)..1, Real.sqrt 2 / gapStar κ s ^ ((3 : ℝ) / 2) = Real.sqrt 2 * κ * (1 + κ) := by
  have hκ0 : 0 < κ := by linarith
  have hcont : Continuous fun s => Real.sqrt 2 / gapStar κ s ^ ((3 : ℝ) / 2) :=
    continuous_const.div ((continuous_gapStar κ).rpow_const fun s => Or.inl (gapStar_pos hκ s).ne')
      fun s => (Real.rpow_pos_of_pos (gapStar_pos hκ s) _).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_F30 hκ s)
    (hcont.intervalIntegrable 0 1)]
  have h1 : gapStar κ 1 = κ⁻¹ ^ 2 := by simp [gapStar]
  have h0 : gapStar κ 0 = 1 := by simp [gapStar]
  simp only [h1, h0, Real.sqrt_sq (inv_nonneg.2 hκ0.le), Real.sqrt_one]
  field_simp
  ring

theorem integral30_subst (hκ : 1 ≤ κ) :
    ∫ v in va κ..vb κ, 1 / gapStar κ (sNat κ v) =
      ∫ s in (0 : ℝ)..1, Real.sqrt 2 / gapStar κ s ^ ((3 : ℝ) / 2) := by
  have hcont : Continuous fun s => Real.sqrt 2 / gapStar κ s ^ ((3 : ℝ) / 2) :=
    continuous_const.div ((continuous_gapStar κ).rpow_const fun s => Or.inl (gapStar_pos hκ s).ne')
      fun s => (Real.rpow_pos_of_pos (gapStar_pos hκ s) _).ne'
  rw [← integral_subst hκ _ hcont]
  exact intervalIntegral.integral_congr fun v _ => inv_eq_subst1 (gapStar_pos hκ _)

/-! ## (34) -/

theorem hasDerivAt_F34 (hκ : 1 ≤ κ) (s : ℝ) :
    HasDerivAt (fun s => Real.sqrt 2 * κ * Real.arctan (((1 + κ ^ 2) * s - κ ^ 2) / κ))
      (Real.sqrt 2 / gapStar κ s) s := by
  have hκ0 : κ ≠ 0 := by positivity
  have hu : HasDerivAt (fun s => ((1 + κ ^ 2) * s - κ ^ 2) / κ) ((1 + κ ^ 2) * 1 / κ) s :=
    (((hasDerivAt_id' s).const_mul (1 + κ ^ 2)).sub_const (κ ^ 2)).div_const κ
  have h := hu.arctan.const_mul (Real.sqrt 2 * κ)
  convert h using 1
  have hid := gapStar_id hκ0 s
  have hw : 1 + (((1 + κ ^ 2) * s - κ ^ 2) / κ) ^ 2 = (1 + κ ^ 2) * gapStar κ s := by
    rw [div_pow]
    linarith
  rw [hw]
  have hD := (gapStar_pos hκ s).ne'
  field_simp

theorem integral34 (hκ : 1 ≤ κ) :
    ∫ s in (0 : ℝ)..1, Real.sqrt 2 / gapStar κ s = Real.pi * κ / Real.sqrt 2 := by
  have hκ0 : 0 < κ := by linarith
  have hcont : Continuous fun s => Real.sqrt 2 / gapStar κ s :=
    continuous_const.div (continuous_gapStar κ) fun s => (gapStar_pos hκ s).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_F34 hκ s)
    (hcont.intervalIntegrable 0 1)]
  have e1 : ((1 + κ ^ 2) * 1 - κ ^ 2) / κ = κ⁻¹ := by field_simp; ring
  have e0 : ((1 + κ ^ 2) * 0 - κ ^ 2) / κ = -κ := by field_simp; ring
  simp only [e1, e0, Real.arctan_neg, Real.arctan_inv_of_pos hκ0]
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  linear_combination Real.pi * hs

theorem integral34_subst (hκ : 1 ≤ κ) :
    ∫ v in va κ..vb κ, 1 / Real.sqrt (gapStar κ (sNat κ v)) = ∫ s in (0 : ℝ)..1, Real.sqrt 2 / gapStar κ s := by
  have hcont : Continuous fun s => Real.sqrt 2 / gapStar κ s :=
    continuous_const.div (continuous_gapStar κ) fun s => (gapStar_pos hκ s).ne'
  rw [← integral_subst hκ _ hcont]
  exact intervalIntegral.integral_congr fun v _ => inv_sqrt_eq_subst2 (gapStar_pos hκ _)

/-- **`Integrals`**. -/
theorem integrals : Integrals := fun _ hκ =>
  ⟨integral30_subst hκ, integral30 hκ, integral34_subst hκ, integral34 hκ⟩

end

end QCertBench.SSOTIME
