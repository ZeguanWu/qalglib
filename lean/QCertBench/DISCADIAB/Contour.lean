import QCertBench.DISCADIAB.RayMatrix

/-!
# DISCADIAB: projections and `X̃` as sector integrals, and their norm bounds

* `specProj_sub_eq_sector`: `P' − P = (2πi)⁻¹ ∮ R'(W' − W)R` (CAS22 (B2), via (B1)).
* `twiddle`: CAS22's `X̃ = −(2πi)⁻¹ ∮ R X R` (38), defined from the eigenprojections, with
  `[W, X̃] = [P, X]` (App. C, the line before (C2)) and `X̃ = (2πi)⁻¹ ∮ R X R` on any sector.
* `norm_sector_two_le`, `norm_sector_three_le`: CAS22 (B6) and (B8) for sector integrals of products
  of two and three resolvents.
-/

namespace QCertBench.DISCADIAB

open MeasureTheory Set Filter Topology Complex Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Sep

variable {θ₁ θ₂ δ : ℝ} {σP : Set ℂ} {W : Matrix ι ι ℂ}

theorem Separates.onArc' (h : Separates θ₁ θ₂ δ σP W) :
    ∀ μ ∈ spectrum ℂ W, OnPArc θ₁ θ₂ δ μ ∨ OnQArc θ₁ θ₂ δ μ := by
  intro μ hμ
  by_cases hm : μ ∈ σP
  · exact Or.inl ((h.onArc hμ).1 hm)
  · exact Or.inr ((h.onArc hμ).2 hm)

theorem Separates.rayOK₁ (h : Separates θ₁ θ₂ δ σP W) (hδ : 0 < δ) :
    ∀ μ ∈ spectrum ℂ W, RayOK θ₁ δ μ := fun μ hμ =>
  (onArc_rayOK h.1 h.2.1 hδ (h.onArc' μ hμ)).1

theorem Separates.rayOK₂ (h : Separates θ₁ θ₂ δ σP W) (hδ : 0 < δ) :
    ∀ μ ∈ spectrum ℂ W, RayOK θ₂ δ μ := fun μ hμ =>
  (onArc_rayOK h.1 h.2.1 hδ (h.onArc' μ hμ)).2

theorem Separates.delta_lt (h : Separates θ₁ θ₂ δ σP W) : δ < Real.pi := by
  linarith [h.delta_le, Real.pi_pos]

/-- `P = ∑ s(μ) E_μ` with the arc indicator `s`. -/
theorem Separates.specProj_eq [IsStarNormal W] (h : Separates θ₁ θ₂ δ σP W) (hδ : 0 < δ) :
    specProj σP W = ∑ μ ∈ spec W, sArc θ₁ θ₂ δ μ • eproj W μ := by
  rw [specProj, cfc_eq_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [h.indicator_eq hδ (mem_spec.mp hμ)]

end Sep

/-! ### `P' − P` -/

/-- `E'_μ (W' − W) E_λ = (μ − λ) E'_μ E_λ`. -/
theorem eproj_sub_eproj (W W' : Matrix ι ι ℂ) [IsStarNormal W] [IsStarNormal W'] (μ l : ℂ) :
    eproj W' μ * (W' - W) * eproj W l = (μ - l) • (eproj W' μ * eproj W l) := by
  rw [mul_sub, sub_mul, eproj_mul' W' μ, mul_assoc, mul_eproj W l, smul_mul_assoc,
    mul_smul_comm, sub_smul]

/-- `∑_{μ,λ} (s(μ) − s(λ)) E'_μ E_λ = P' − P`. -/
theorem sum_sArc_sub (θ₁ θ₂ δ : ℝ) (W W' : Matrix ι ι ℂ) [IsStarNormal W] [IsStarNormal W'] :
    ∑ μ ∈ spec W', ∑ l ∈ spec W, (sArc θ₁ θ₂ δ μ - sArc θ₁ θ₂ δ l) • (eproj W' μ * eproj W l) =
      (∑ μ ∈ spec W', sArc θ₁ θ₂ δ μ • eproj W' μ) - ∑ l ∈ spec W, sArc θ₁ θ₂ δ l • eproj W l := by
  simp_rw [sub_smul, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.smul_sum, ← Finset.mul_sum, sum_eproj, mul_one]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.smul_sum, ← Finset.sum_mul, sum_eproj, one_mul]

/-- The coefficient identity: `c (μ − λ) = 2πi(s(μ) − s(λ))` for `c = 2πi(s(μ) − s(λ))/(μ − λ)`. -/
theorem coeff_mul_sub (f : ℂ → ℂ) (μ l : ℂ) :
    2 * Real.pi * I * (f μ - f l) / (μ - l) * (μ - l) = 2 * Real.pi * I * (f μ - f l) := by
  by_cases h : μ = l
  · subst h; simp
  · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

/-- CAS22 (B2): `P' − P = (2πi)⁻¹ ∮ R'(W' − W)R`, on any sector whose arcs separate both spectra. -/
theorem specProj_sub_eq_sector {θ₁ θ₂ δ : ℝ} (hδ : 0 < δ) {σP σP' : Set ℂ}
    (W W' : Matrix ι ι ℂ) [IsStarNormal W] [IsStarNormal W'] (h : Separates θ₁ θ₂ δ σP W)
    (h' : Separates θ₁ θ₂ δ σP' W') :
    sectorInt θ₁ θ₂ (fun z => res W' z * (W' - W) * res W z) =
      (2 * Real.pi * I) • (specProj σP' W' - specProj σP W) := by
  rw [sectorInt_res_pair h.1 h.2.1 hδ W W' (W' - W) h.onArc' h'.onArc',
    h.specProj_eq hδ, h'.specProj_eq hδ, ← sum_sArc_sub, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eproj_sub_eproj, smul_smul, coeff_mul_sub (sArc θ₁ θ₂ δ), smul_smul]

/-! ### `X̃` -/

/-- CAS22 (38): `X̃ = ∑_{μ, λ} (1_{σ_P}(μ) − 1_{σ_P}(λ))/(μ − λ) E_μ X E_λ`, the value of
`−(2πi)⁻¹ ∮_Γ R X R dz` with (19)'s orientation (`twiddle_eq_sector`). -/
noncomputable def twiddle (S : Set ℂ) (W X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ μ ∈ spec W, ∑ l ∈ spec W,
    ((S.indicator (fun _ => (1 : ℂ)) μ - S.indicator (fun _ => (1 : ℂ)) l) / (μ - l)) •
      (eproj W μ * X * eproj W l)

theorem twiddle_eq_sector {θ₁ θ₂ δ : ℝ} (hδ : 0 < δ) {σP : Set ℂ} (W X : Matrix ι ι ℂ)
    [IsStarNormal W] (h : Separates θ₁ θ₂ δ σP W) :
    sectorInt θ₁ θ₂ (fun z => res W z * X * res W z) = (2 * Real.pi * I) • twiddle σP W X := by
  rw [sectorInt_res_pair h.1 h.2.1 hδ W W X h.onArc' h.onArc', twiddle, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [smul_smul, h.indicator_eq hδ (mem_spec.mp hμ), h.indicator_eq hδ (mem_spec.mp hl)]
  ring_nf

/-- App. C: `[W, X̃] = [P, X]`. -/
theorem twiddle_comm (S : Set ℂ) (W X : Matrix ι ι ℂ) [IsStarNormal W] :
    W * twiddle S W X - twiddle S W X * W = specProj S W * X - X * specProj S W := by
  set s : ℂ → ℂ := S.indicator fun _ => (1 : ℂ)
  have hP : specProj S W = ∑ μ ∈ spec W, s μ • eproj W μ := cfc_eq_sum W s
  have h1 : ∀ μ l : ℂ, W * (eproj W μ * X * eproj W l) - eproj W μ * X * eproj W l * W =
      (μ - l) • (eproj W μ * X * eproj W l) := by
    intro μ l
    rw [← mul_assoc, ← mul_assoc, mul_eproj, mul_assoc (eproj W μ * X), eproj_mul' W l]
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, sub_smul]
  have h2 : W * twiddle S W X - twiddle S W X * W = ∑ μ ∈ spec W, ∑ l ∈ spec W,
      (s μ - s l) • (eproj W μ * X * eproj W l) := by
    rw [twiddle, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, h1, smul_smul]
    congr 1
    by_cases h : μ = l
    · subst h; simp
    · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
  rw [h2, hP]
  simp_rw [sub_smul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.smul_sum, ← Finset.mul_sum, sum_eproj, mul_one, smul_mul_assoc]
  · rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.smul_sum, ← Finset.sum_mul, ← Finset.sum_mul, sum_eproj, one_mul, mul_smul_comm]

/-! ### Norm bounds (CAS22 (B6), (B8)) -/

section Norms

variable {θ δ : ℝ}

theorem norm_res_two_le (h0 : 0 < δ) (h1 : δ < Real.pi) (W W' X : Matrix ι ι ℂ)
    [IsStarNormal W] [IsStarNormal W'] (hW : ∀ μ ∈ spectrum ℂ W, RayOK θ δ μ)
    (hW' : ∀ μ ∈ spectrum ℂ W', RayOK θ δ μ) {r : ℝ} (hr : 0 ≤ r) :
    ‖res W' (r * exp (θ * I)) * X * res W (r * exp (θ * I))‖ ≤
      ‖X‖ * (1 / qd (Real.cos δ) (Real.sin δ) r) := by
  have hq := qd_angle_pos h0 h1 r
  have a := norm_res_ray_le W' h0 h1 hW' hr
  have b := norm_res_ray_le W h0 h1 hW hr
  have hs : √(qd (Real.cos δ) (Real.sin δ) r) * √(qd (Real.cos δ) (Real.sin δ) r) =
      qd (Real.cos δ) (Real.sin δ) r := Real.mul_self_sqrt hq.le
  calc _ ≤ ‖res W' (r * exp (θ * I))‖ * ‖X‖ * ‖res W (r * exp (θ * I))‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 / √(qd (Real.cos δ) (Real.sin δ) r) * ‖X‖ * (1 / √(qd (Real.cos δ) (Real.sin δ) r)) := by
        gcongr
    _ = ‖X‖ * (1 / (√(qd (Real.cos δ) (Real.sin δ) r) * √(qd (Real.cos δ) (Real.sin δ) r))) := by
        ring
    _ = ‖X‖ * (1 / qd (Real.cos δ) (Real.sin δ) r) := by rw [hs]

theorem norm_res_three_le (h0 : 0 < δ) (h1 : δ < Real.pi) (W₁ W₂ W₃ X Y : Matrix ι ι ℂ)
    [IsStarNormal W₁] [IsStarNormal W₂] [IsStarNormal W₃]
    (h₁ : ∀ μ ∈ spectrum ℂ W₁, RayOK θ δ μ) (h₂ : ∀ μ ∈ spectrum ℂ W₂, RayOK θ δ μ)
    (h₃ : ∀ μ ∈ spectrum ℂ W₃, RayOK θ δ μ) {r : ℝ} (hr : 0 ≤ r) :
    ‖res W₁ (r * exp (θ * I)) * X * res W₂ (r * exp (θ * I)) * Y * res W₃ (r * exp (θ * I))‖ ≤
      ‖X‖ * ‖Y‖ * (1 / (qd (Real.cos δ) (Real.sin δ) r * √(qd (Real.cos δ) (Real.sin δ) r))) := by
  have hq := qd_angle_pos h0 h1 r
  set q := qd (Real.cos δ) (Real.sin δ) r
  have a := norm_res_ray_le W₁ h0 h1 h₁ hr
  have b := norm_res_ray_le W₂ h0 h1 h₂ hr
  have c := norm_res_ray_le W₃ h0 h1 h₃ hr
  have hsq : 0 < √q := Real.sqrt_pos.mpr hq
  have hs : √q * √q = q := Real.mul_self_sqrt hq.le
  calc _ ≤ ‖res W₁ (r * exp (θ * I))‖ * ‖X‖ * ‖res W₂ (r * exp (θ * I))‖ * ‖Y‖ *
          ‖res W₃ (r * exp (θ * I))‖ := by
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
          (norm_nonneg _))
    _ ≤ 1 / √q * ‖X‖ * (1 / √q) * ‖Y‖ * (1 / √q) := by gcongr
    _ = ‖X‖ * ‖Y‖ * (1 / (√q * √q * √q)) := by ring
    _ = ‖X‖ * ‖Y‖ * (1 / (q * √q)) := by rw [hs]

end Norms


section SectorNorms

variable {θ₁ θ₂ δ : ℝ} {σP σP' σP'' : Set ℂ}

/-- CAS22 (B6): `‖∮ R' X R‖ ≤ 2‖X‖ (π − δ)/sin δ ≤ 2π‖X‖/δ`, with `δ = Δ/2`. -/
theorem norm_sector_two_le (hδ : 0 < δ) (W W' X : Matrix ι ι ℂ) [IsStarNormal W]
    [IsStarNormal W'] (h : Separates θ₁ θ₂ δ σP W) (h' : Separates θ₁ θ₂ δ σP' W') :
    ‖sectorInt θ₁ θ₂ (fun z => res W' z * X * res W z)‖ ≤ 2 * Real.pi * ‖X‖ / δ := by
  have hδπ := h.delta_lt
  have hs := Real.sin_pos_of_pos_of_lt_pi hδ hδπ
  have hg : IntegrableOn (fun r => ‖X‖ * (1 / qd (Real.cos δ) (Real.sin δ) r)) (Ioi 0) :=
    (integrableOn_inv_qd _ hs).const_mul _
  have k1 := fun r (hr : (0 : ℝ) < r) =>
    norm_res_two_le (θ := θ₁) hδ hδπ W W' X (h.rayOK₁ hδ) (h'.rayOK₁ hδ) hr.le
  have k2 := fun r (hr : (0 : ℝ) < r) =>
    norm_res_two_le (θ := θ₂) hδ hδπ W W' X (h.rayOK₂ hδ) (h'.rayOK₂ hδ) hr.le
  refine (norm_sectorInt_le (F := fun z => res W' z * X * res W z) hg k1 k2).trans ?_
  rw [integral_const_mul, integral_inv_qd_angle hδ hδπ]
  have := pi_sub_div_sin_le hδ h.delta_le
  have hX := norm_nonneg X
  calc 2 * (‖X‖ * ((Real.pi - δ) / Real.sin δ)) ≤ 2 * (‖X‖ * (Real.pi / δ)) := by gcongr
    _ = 2 * Real.pi * ‖X‖ / δ := by ring

/-- CAS22 (B8): `‖∮ R₁ X R₂ Y R₃‖ ≤ 2‖X‖‖Y‖/(1 − cos δ)`. -/
theorem norm_sector_three_le (hδ : 0 < δ) (W₁ W₂ W₃ X Y : Matrix ι ι ℂ) [IsStarNormal W₁]
    [IsStarNormal W₂] [IsStarNormal W₃] (h₁ : Separates θ₁ θ₂ δ σP W₁)
    (h₂ : Separates θ₁ θ₂ δ σP' W₂) (h₃ : Separates θ₁ θ₂ δ σP'' W₃) :
    ‖sectorInt θ₁ θ₂ (fun z => res W₁ z * X * res W₂ z * Y * res W₃ z)‖ ≤
      2 * (‖X‖ * ‖Y‖) / (1 - Real.cos δ) := by
  have hδπ := h₁.delta_lt
  have hs := Real.sin_pos_of_pos_of_lt_pi hδ hδπ
  have hg : IntegrableOn (fun r => ‖X‖ * ‖Y‖ *
      (1 / (qd (Real.cos δ) (Real.sin δ) r * √(qd (Real.cos δ) (Real.sin δ) r)))) (Ioi 0) :=
    (integrableOn_three_halves _ hs).const_mul _
  have k1 := fun r (hr : (0 : ℝ) < r) => norm_res_three_le (θ := θ₁) hδ hδπ W₁ W₂ W₃ X Y
    (h₁.rayOK₁ hδ) (h₂.rayOK₁ hδ) (h₃.rayOK₁ hδ) hr.le
  have k2 := fun r (hr : (0 : ℝ) < r) => norm_res_three_le (θ := θ₂) hδ hδπ W₁ W₂ W₃ X Y
    (h₁.rayOK₂ hδ) (h₂.rayOK₂ hδ) (h₃.rayOK₂ hδ) hr.le
  refine (norm_sectorInt_le (F := fun z => res W₁ z * X * res W₂ z * Y * res W₃ z) hg k1
    k2).trans ?_
  rw [integral_const_mul, integral_three_halves_angle hδ hδπ]
  apply le_of_eq
  ring

/-! ### Integrability of the integrands on the rays -/

theorem integrableOn_two (hδ : 0 < δ) (hδπ : δ < Real.pi) (θ : ℝ) (W W' X : Matrix ι ι ℂ)
    [IsStarNormal W] [IsStarNormal W'] (hW : ∀ μ ∈ spectrum ℂ W, RayOK θ δ μ)
    (hW' : ∀ μ ∈ spectrum ℂ W', RayOK θ δ μ) :
    IntegrableOn (fun r : ℝ => exp (θ * I) •
      (res W' (r * exp (θ * I)) * X * res W (r * exp (θ * I)))) (Ioi 0) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hδ hδπ
  have hc : ContinuousOn (fun r : ℝ => res W' (r * exp (θ * I)) * X * res W (r * exp (θ * I)))
      (Ici 0) :=
    ((continuousOn_res_ray W' hδ hδπ hW').mul continuousOn_const).mul
      (continuousOn_res_ray W hδ hδπ hW)
  exact integrableOn_ray (θ := θ) (F := fun z => res W' z * X * res W z) hc
    ((integrableOn_inv_qd _ hs).const_mul ‖X‖)
    (fun r hr => norm_res_two_le (θ := θ) hδ hδπ W W' X hW hW' hr.le)

theorem integrableOn_three (hδ : 0 < δ) (hδπ : δ < Real.pi) (θ : ℝ)
    (W₁ W₂ W₃ X Y : Matrix ι ι ℂ) [IsStarNormal W₁] [IsStarNormal W₂] [IsStarNormal W₃]
    (h₁ : ∀ μ ∈ spectrum ℂ W₁, RayOK θ δ μ) (h₂ : ∀ μ ∈ spectrum ℂ W₂, RayOK θ δ μ)
    (h₃ : ∀ μ ∈ spectrum ℂ W₃, RayOK θ δ μ) :
    IntegrableOn (fun r : ℝ => exp (θ * I) • (res W₁ (r * exp (θ * I)) * X *
      res W₂ (r * exp (θ * I)) * Y * res W₃ (r * exp (θ * I)))) (Ioi 0) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hδ hδπ
  have hc : ContinuousOn (fun r : ℝ => res W₁ (r * exp (θ * I)) * X *
      res W₂ (r * exp (θ * I)) * Y * res W₃ (r * exp (θ * I))) (Ici 0) :=
    ((((continuousOn_res_ray W₁ hδ hδπ h₁).mul continuousOn_const).mul
      (continuousOn_res_ray W₂ hδ hδπ h₂)).mul continuousOn_const).mul
      (continuousOn_res_ray W₃ hδ hδπ h₃)
  exact integrableOn_ray (θ := θ) (F := fun z => res W₁ z * X * res W₂ z * Y * res W₃ z) hc
    ((integrableOn_three_halves _ hs).const_mul (‖X‖ * ‖Y‖))
    (fun r hr => norm_res_three_le (θ := θ) hδ hδπ W₁ W₂ W₃ X Y h₁ h₂ h₃ hr.le)

end SectorNorms

end QCertBench.DISCADIAB
