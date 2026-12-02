import QCertBench.DISCADIAB.Contour
import QCertBench.DISCADIAB.KatoRot

/-!
# DISCADIAB: Lemmas 6 and 12 on a window of steps

For normal matrices `W₀, W₁, W₂` whose spectra one pair of arcs separates (at `δ = Δ/2`):
* `norm_specProj_sub_le`: `‖P₁ − P₀‖ ≤ ‖W₁ − W₀‖/δ` (CAS22 (B3)–(B7));
* `norm_specProj_second_le`: `‖D⁽²⁾P‖ ≤ ‖D⁽²⁾W‖/δ + (‖DW₀‖² + ‖DW₁‖‖DW₀‖)/(π(1 − cos δ))`
  (CAS22 (B9)–(B13));
* `norm_twiddle_le`: `‖X̃‖ ≤ ‖X‖/δ` (CAS22 (62), (64));
* `norm_twiddle_sub_le`: `‖X̃₁ − X̃₀‖ ≤ ‖X₁ − X₀‖/δ + 2‖DW‖‖X₀‖/(π(1 − cos δ))` (CAS22 (63), (65)–(70)).
-/

namespace QCertBench.DISCADIAB

open MeasureTheory Set Filter Topology Complex Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Generalities -/

theorem specProj_isStarProjection (S : Set ℂ) (W : Matrix ι ι ℂ) [IsStarNormal W] :
    IsStarProjection (specProj S W) := by
  have hc := continuousOn_spectrum W (S.indicator fun _ => (1 : ℂ))
  refine ⟨?_, ?_⟩
  · unfold IsIdempotentElem specProj
    rw [← cfc_mul (hf := hc) (hg := hc)]
    refine cfc_congr fun x _ => ?_
    by_cases h : x ∈ S <;> simp [h]
  · unfold IsSelfAdjoint specProj
    rw [← cfc_star]
    refine cfc_congr fun x _ => ?_
    by_cases h : x ∈ S <;> simp [h]

theorem norm_inv_two_pi_I : ‖(2 * Real.pi * I : ℂ)⁻¹‖ = 1 / (2 * Real.pi) := by
  rw [norm_inv, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, one_div]

theorem two_pi_I_ne : (2 * Real.pi * I : ℂ) ≠ 0 := by
  have := Real.pi_pos
  simp [this.ne']

theorem sectorInt_sub {θ₁ θ₂ : ℝ} {F G : ℂ → Matrix ι ι ℂ}
    (hF1 : IntegrableOn (fun r : ℝ => exp (θ₁ * I) • F (r * exp (θ₁ * I))) (Ioi 0))
    (hF2 : IntegrableOn (fun r : ℝ => exp (θ₂ * I) • F (r * exp (θ₂ * I))) (Ioi 0))
    (hG1 : IntegrableOn (fun r : ℝ => exp (θ₁ * I) • G (r * exp (θ₁ * I))) (Ioi 0))
    (hG2 : IntegrableOn (fun r : ℝ => exp (θ₂ * I) • G (r * exp (θ₂ * I))) (Ioi 0)) :
    sectorInt θ₁ θ₂ (fun z => F z - G z) = sectorInt θ₁ θ₂ F - sectorInt θ₁ θ₂ G := by
  unfold sectorInt rayInt
  simp only [smul_sub]
  rw [integral_sub hF1 hG1, integral_sub hF2 hG2]
  abel

theorem integrableOn_smul_sub {c : ℂ} {f g : ℝ → Matrix ι ι ℂ}
    (hf : IntegrableOn (fun r => c • f r) (Ioi 0)) (hg : IntegrableOn (fun r => c • g r) (Ioi 0)) :
    IntegrableOn (fun r => c • (f r - g r)) (Ioi 0) :=
  (hf.sub hg).congr_fun (fun r _ => by simp [smul_sub]) measurableSet_Ioi

theorem sectorInt_congr {θ₁ θ₂ : ℝ} {F G : ℂ → Matrix ι ι ℂ}
    (h1 : ∀ r : ℝ, 0 < r → F (r * exp (θ₁ * I)) = G (r * exp (θ₁ * I)))
    (h2 : ∀ r : ℝ, 0 < r → F (r * exp (θ₂ * I)) = G (r * exp (θ₂ * I))) :
    sectorInt θ₁ θ₂ F = sectorInt θ₁ θ₂ G := by
  unfold sectorInt rayInt
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by simp only [h1 r hr]
  · exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by simp only [h2 r hr]

theorem rayOK_not_mem {θ δ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi) {W : Matrix ι ι ℂ}
    (hW : ∀ μ ∈ spectrum ℂ W, RayOK θ δ μ) {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) * exp (θ * I) ∉ spectrum ℂ W := by
  intro hm
  obtain ⟨φ, hφe, hφ⟩ := hW _ hm
  exact exp_sub_ray_ne h0 h1 hφ hr (by rw [← hφe, sub_self])

/-! ### Lemma 6 -/

section Window

variable {θ₁ θ₂ δ : ℝ} {σ₀ σ₁ σ₂ : Set ℂ} {W₀ W₁ W₂ : Matrix ι ι ℂ}
  [IsStarNormal W₀] [IsStarNormal W₁] [IsStarNormal W₂]

/-- CAS22 (B7): `‖P₁ − P₀‖ ≤ ‖W₁ − W₀‖/δ`, i.e. `2‖DW‖/Δ`. -/
theorem norm_specProj_sub_le (hδ : 0 < δ) (h₀ : Separates θ₁ θ₂ δ σ₀ W₀)
    (h₁ : Separates θ₁ θ₂ δ σ₁ W₁) :
    ‖specProj σ₁ W₁ - specProj σ₀ W₀‖ ≤ ‖W₁ - W₀‖ / δ := by
  have e := specProj_sub_eq_sector hδ W₀ W₁ h₀ h₁
  have hb := norm_sector_two_le hδ W₀ W₁ (W₁ - W₀) h₀ h₁
  rw [e, norm_smul] at hb
  have hπ := Real.pi_pos
  rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hπ.le] at hb
  rw [le_div_iff₀ hδ]
  rw [le_div_iff₀ hδ] at hb
  nlinarith [norm_nonneg (specProj σ₁ W₁ - specProj σ₀ W₀)]

/-- The second difference of the resolvents, pointwise (the correct form of CAS22 (B9)):
`R₂ DW₁ R₁ − R₁ DW₀ R₀ = R₂ D²W R₁ − R₂ DW₀ R₁ DW₀ R₀ − R₂ DW₁ R₁ DW₀ R₀`. -/
theorem res_second_diff {R₀ R₁ R₂ D₀ D₁ : Matrix ι ι ℂ} (hA : R₂ - R₁ = -(R₂ * D₁ * R₁))
    (hB : R₁ - R₀ = -(R₁ * D₀ * R₀)) :
    R₂ * D₁ * R₁ - R₁ * D₀ * R₀ =
      R₂ * (D₁ - D₀) * R₁ - R₂ * D₀ * R₁ * D₀ * R₀ - R₂ * D₁ * R₁ * D₀ * R₀ := by
  have eA : R₁ = R₂ + R₂ * D₁ * R₁ := by
    rw [← sub_eq_zero, show R₁ - (R₂ + R₂ * D₁ * R₁) = -((R₂ - R₁) + R₂ * D₁ * R₁) by
      noncomm_ring, hA]
    noncomm_ring
  have eB : R₀ = R₁ + R₁ * D₀ * R₀ := by
    rw [← sub_eq_zero, show R₀ - (R₁ + R₁ * D₀ * R₀) = -((R₁ - R₀) + R₁ * D₀ * R₀) by
      noncomm_ring, hB]
    noncomm_ring
  have k1 : R₁ * D₀ * R₀ = R₂ * D₀ * R₀ + R₂ * D₁ * R₁ * D₀ * R₀ := by
    conv_lhs => rw [eA]
    noncomm_ring
  have k2 : R₂ * D₀ * R₀ = R₂ * D₀ * R₁ + R₂ * D₀ * R₁ * D₀ * R₀ := by
    conv_lhs => rw [eB]
    noncomm_ring
  rw [k1, k2]
  noncomm_ring

/-- CAS22 (B13): `‖D⁽²⁾P‖ ≤ ‖D⁽²⁾W‖/δ + (‖DW₀‖² + ‖DW₁‖‖DW₀‖)/(π(1 − cos δ))`. -/
theorem norm_specProj_second_le (hδ : 0 < δ) (h₀ : Separates θ₁ θ₂ δ σ₀ W₀)
    (h₁ : Separates θ₁ θ₂ δ σ₁ W₁) (h₂ : Separates θ₁ θ₂ δ σ₂ W₂) :
    ‖(specProj σ₂ W₂ - specProj σ₁ W₁) - (specProj σ₁ W₁ - specProj σ₀ W₀)‖ ≤
      ‖(W₂ - W₁) - (W₁ - W₀)‖ / δ +
        (‖W₁ - W₀‖ * ‖W₁ - W₀‖ + ‖W₂ - W₁‖ * ‖W₁ - W₀‖) / (Real.pi * (1 - Real.cos δ)) := by
  have hδπ := h₀.delta_lt
  have hπ := Real.pi_pos
  have hc : 0 < 1 - Real.cos δ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hδπ.le hδ
    simp at this; linarith
  set D₀ := W₁ - W₀
  set D₁ := W₂ - W₁
  -- the two sector integrals and their difference
  have e1 := specProj_sub_eq_sector hδ W₁ W₂ h₁ h₂
  have e0 := specProj_sub_eq_sector hδ W₀ W₁ h₀ h₁
  have a1 := integrableOn_two hδ hδπ θ₁ W₁ W₂ D₁ (h₁.rayOK₁ hδ) (h₂.rayOK₁ hδ)
  have a2 := integrableOn_two hδ hδπ θ₂ W₁ W₂ D₁ (h₁.rayOK₂ hδ) (h₂.rayOK₂ hδ)
  have b1 := integrableOn_two hδ hδπ θ₁ W₀ W₁ D₀ (h₀.rayOK₁ hδ) (h₁.rayOK₁ hδ)
  have b2 := integrableOn_two hδ hδπ θ₂ W₀ W₁ D₀ (h₀.rayOK₂ hδ) (h₁.rayOK₂ hδ)
  have c1 := integrableOn_two hδ hδπ θ₁ W₁ W₂ (D₁ - D₀) (h₁.rayOK₁ hδ) (h₂.rayOK₁ hδ)
  have c2 := integrableOn_two hδ hδπ θ₂ W₁ W₂ (D₁ - D₀) (h₁.rayOK₂ hδ) (h₂.rayOK₂ hδ)
  have d1 := integrableOn_three hδ hδπ θ₁ W₂ W₁ W₀ D₀ D₀ (h₂.rayOK₁ hδ) (h₁.rayOK₁ hδ)
    (h₀.rayOK₁ hδ)
  have d2 := integrableOn_three hδ hδπ θ₂ W₂ W₁ W₀ D₀ D₀ (h₂.rayOK₂ hδ) (h₁.rayOK₂ hδ)
    (h₀.rayOK₂ hδ)
  have f1 := integrableOn_three hδ hδπ θ₁ W₂ W₁ W₀ D₁ D₀ (h₂.rayOK₁ hδ) (h₁.rayOK₁ hδ)
    (h₀.rayOK₁ hδ)
  have f2 := integrableOn_three hδ hδπ θ₂ W₂ W₁ W₀ D₁ D₀ (h₂.rayOK₂ hδ) (h₁.rayOK₂ hδ)
    (h₀.rayOK₂ hδ)
  have key : (2 * Real.pi * I) • ((specProj σ₂ W₂ - specProj σ₁ W₁) -
      (specProj σ₁ W₁ - specProj σ₀ W₀)) =
      sectorInt θ₁ θ₂ (fun z => res W₂ z * (D₁ - D₀) * res W₁ z) -
        sectorInt θ₁ θ₂ (fun z => res W₂ z * D₀ * res W₁ z * D₀ * res W₀ z) -
        sectorInt θ₁ θ₂ (fun z => res W₂ z * D₁ * res W₁ z * D₀ * res W₀ z) := by
    rw [smul_sub, ← e1, ← e0, ← sectorInt_sub (F := fun z => res W₂ z * D₁ * res W₁ z)
      (G := fun z => res W₁ z * D₀ * res W₀ z) a1 a2 b1 b2]
    have pt : ∀ θ : ℝ, (∀ μ ∈ spectrum ℂ W₀, RayOK θ δ μ) → (∀ μ ∈ spectrum ℂ W₁, RayOK θ δ μ) →
        (∀ μ ∈ spectrum ℂ W₂, RayOK θ δ μ) → ∀ r : ℝ, 0 < r →
        res W₂ (r * exp (θ * I)) * D₁ * res W₁ (r * exp (θ * I)) -
          res W₁ (r * exp (θ * I)) * D₀ * res W₀ (r * exp (θ * I)) =
        res W₂ (r * exp (θ * I)) * (D₁ - D₀) * res W₁ (r * exp (θ * I)) -
          res W₂ (r * exp (θ * I)) * D₀ * res W₁ (r * exp (θ * I)) * D₀ *
            res W₀ (r * exp (θ * I)) -
          res W₂ (r * exp (θ * I)) * D₁ * res W₁ (r * exp (θ * I)) * D₀ *
            res W₀ (r * exp (θ * I)) := by
      intro θ k₀ k₁ k₂ r hr
      exact res_second_diff
        (res_sub_res W₁ W₂ (rayOK_not_mem hδ hδπ k₁ hr.le) (rayOK_not_mem hδ hδπ k₂ hr.le))
        (res_sub_res W₀ W₁ (rayOK_not_mem hδ hδπ k₀ hr.le) (rayOK_not_mem hδ hδπ k₁ hr.le))
    rw [sectorInt_congr (G := fun z => (res W₂ z * (D₁ - D₀) * res W₁ z -
        res W₂ z * D₀ * res W₁ z * D₀ * res W₀ z) - res W₂ z * D₁ * res W₁ z * D₀ * res W₀ z)
      (pt θ₁ (h₀.rayOK₁ hδ) (h₁.rayOK₁ hδ) (h₂.rayOK₁ hδ))
      (pt θ₂ (h₀.rayOK₂ hδ) (h₁.rayOK₂ hδ) (h₂.rayOK₂ hδ))]
    rw [sectorInt_sub (F := fun z => res W₂ z * (D₁ - D₀) * res W₁ z -
        res W₂ z * D₀ * res W₁ z * D₀ * res W₀ z)
      (G := fun z => res W₂ z * D₁ * res W₁ z * D₀ * res W₀ z) (integrableOn_smul_sub c1 d1) (integrableOn_smul_sub c2 d2) f1 f2,
      sectorInt_sub (F := fun z => res W₂ z * (D₁ - D₀) * res W₁ z)
      (G := fun z => res W₂ z * D₀ * res W₁ z * D₀ * res W₀ z) c1 c2 d1 d2]
  have n1 := norm_sector_two_le hδ W₁ W₂ (D₁ - D₀) h₁ h₂
  have n2 := norm_sector_three_le hδ W₂ W₁ W₀ D₀ D₀ h₂ h₁ h₀
  have n3 := norm_sector_three_le hδ W₂ W₁ W₀ D₁ D₀ h₂ h₁ h₀
  have hn : ‖(2 * Real.pi * I) • ((specProj σ₂ W₂ - specProj σ₁ W₁) -
      (specProj σ₁ W₁ - specProj σ₀ W₀))‖ ≤
      2 * Real.pi * ‖D₁ - D₀‖ / δ + 2 * (‖D₀‖ * ‖D₀‖) / (1 - Real.cos δ) +
        2 * (‖D₁‖ * ‖D₀‖) / (1 - Real.cos δ) := by
    rw [key]
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ((norm_sub_le _ _).trans (add_le_add n1 n2)) n3
  rw [norm_smul, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hπ.le] at hn
  set N := ‖(specProj σ₂ W₂ - specProj σ₁ W₁) - (specProj σ₁ W₁ - specProj σ₀ W₀)‖
  have : N = (2 * Real.pi * N) / (2 * Real.pi) := by field_simp
  rw [this, div_le_iff₀ (by positivity)]
  calc 2 * Real.pi * N ≤ _ := hn
    _ = (‖D₁ - D₀‖ / δ + (‖D₀‖ * ‖D₀‖ + ‖D₁‖ * ‖D₀‖) / (Real.pi * (1 - Real.cos δ))) *
          (2 * Real.pi) := by
        field_simp
        ring

/-! ### Lemma 12 -/

/-- CAS22 (62), (64): `‖X̃‖ ≤ ‖X‖/δ`, i.e. `2‖X‖/Δ₀`. -/
theorem norm_twiddle_le (hδ : 0 < δ) (h₀ : Separates θ₁ θ₂ δ σ₀ W₀) (X : Matrix ι ι ℂ) :
    ‖twiddle σ₀ W₀ X‖ ≤ ‖X‖ / δ := by
  have e := twiddle_eq_sector hδ W₀ X h₀
  have hb := norm_sector_two_le hδ W₀ W₀ X h₀ h₀
  rw [e, norm_smul] at hb
  have hπ := Real.pi_pos
  rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hπ.le] at hb
  rw [le_div_iff₀ hδ]
  rw [le_div_iff₀ hδ] at hb
  nlinarith [norm_nonneg (twiddle σ₀ W₀ X)]

/-- The difference of `R X R` at two steps, pointwise (CAS22 (65)):
`R₁X₁R₁ − R₀X₀R₀ = R₁(X₁ − X₀)R₁ − R₁ DW R₀ X₀ R₁ − R₀ X₀ R₁ DW R₀`. -/
theorem res_twiddle_diff {R₀ R₁ D X₀ X₁ : Matrix ι ι ℂ} (hB : R₁ - R₀ = -(R₁ * D * R₀)) :
    R₁ * X₁ * R₁ - R₀ * X₀ * R₀ =
      R₁ * (X₁ - X₀) * R₁ - R₁ * D * R₀ * X₀ * R₁ - R₀ * X₀ * R₁ * D * R₀ := by
  have eB : R₀ = R₁ + R₁ * D * R₀ := by
    rw [← sub_eq_zero, show R₀ - (R₁ + R₁ * D * R₀) = -((R₁ - R₀) + R₁ * D * R₀) by
      noncomm_ring, hB]
    noncomm_ring
  have k1 : R₀ * X₀ * R₀ = R₀ * X₀ * (R₁ + R₁ * D * R₀) := by rw [← eB]
  have k2 : R₀ * X₀ * R₁ = (R₁ + R₁ * D * R₀) * X₀ * R₁ := by rw [← eB]
  calc R₁ * X₁ * R₁ - R₀ * X₀ * R₀
      = R₁ * X₁ * R₁ - (R₀ * X₀ * R₁ + R₀ * X₀ * R₁ * D * R₀) := by rw [k1]; noncomm_ring
    _ = R₁ * X₁ * R₁ - ((R₁ + R₁ * D * R₀) * X₀ * R₁ + R₀ * X₀ * R₁ * D * R₀) := by
        rw [k2]
    _ = _ := by noncomm_ring

/-- CAS22 (63): `‖X̃₁ − X̃₀‖ ≤ ‖X₁ − X₀‖/δ + 2‖W₁ − W₀‖‖X₀‖/(π(1 − cos δ))`. -/
theorem norm_twiddle_sub_le (hδ : 0 < δ) (h₀ : Separates θ₁ θ₂ δ σ₀ W₀)
    (h₁ : Separates θ₁ θ₂ δ σ₁ W₁) (X₀ X₁ : Matrix ι ι ℂ) :
    ‖twiddle σ₁ W₁ X₁ - twiddle σ₀ W₀ X₀‖ ≤
      ‖X₁ - X₀‖ / δ + 2 * ‖W₁ - W₀‖ * ‖X₀‖ / (Real.pi * (1 - Real.cos δ)) := by
  have hδπ := h₀.delta_lt
  have hπ := Real.pi_pos
  have hc : 0 < 1 - Real.cos δ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hδπ.le hδ
    simp at this; linarith
  set D := W₁ - W₀
  have e1 := twiddle_eq_sector hδ W₁ X₁ h₁
  have e0 := twiddle_eq_sector hδ W₀ X₀ h₀
  have a1 := integrableOn_two hδ hδπ θ₁ W₁ W₁ X₁ (h₁.rayOK₁ hδ) (h₁.rayOK₁ hδ)
  have a2 := integrableOn_two hδ hδπ θ₂ W₁ W₁ X₁ (h₁.rayOK₂ hδ) (h₁.rayOK₂ hδ)
  have b1 := integrableOn_two hδ hδπ θ₁ W₀ W₀ X₀ (h₀.rayOK₁ hδ) (h₀.rayOK₁ hδ)
  have b2 := integrableOn_two hδ hδπ θ₂ W₀ W₀ X₀ (h₀.rayOK₂ hδ) (h₀.rayOK₂ hδ)
  have c1 := integrableOn_two hδ hδπ θ₁ W₁ W₁ (X₁ - X₀) (h₁.rayOK₁ hδ) (h₁.rayOK₁ hδ)
  have c2 := integrableOn_two hδ hδπ θ₂ W₁ W₁ (X₁ - X₀) (h₁.rayOK₂ hδ) (h₁.rayOK₂ hδ)
  have d1 := integrableOn_three hδ hδπ θ₁ W₁ W₀ W₁ D X₀ (h₁.rayOK₁ hδ) (h₀.rayOK₁ hδ)
    (h₁.rayOK₁ hδ)
  have d2 := integrableOn_three hδ hδπ θ₂ W₁ W₀ W₁ D X₀ (h₁.rayOK₂ hδ) (h₀.rayOK₂ hδ)
    (h₁.rayOK₂ hδ)
  have f1 := integrableOn_three hδ hδπ θ₁ W₀ W₁ W₀ X₀ D (h₀.rayOK₁ hδ) (h₁.rayOK₁ hδ)
    (h₀.rayOK₁ hδ)
  have f2 := integrableOn_three hδ hδπ θ₂ W₀ W₁ W₀ X₀ D (h₀.rayOK₂ hδ) (h₁.rayOK₂ hδ)
    (h₀.rayOK₂ hδ)
  have key : (2 * Real.pi * I) • (twiddle σ₁ W₁ X₁ - twiddle σ₀ W₀ X₀) =
      sectorInt θ₁ θ₂ (fun z => res W₁ z * (X₁ - X₀) * res W₁ z) -
        sectorInt θ₁ θ₂ (fun z => res W₁ z * D * res W₀ z * X₀ * res W₁ z) -
        sectorInt θ₁ θ₂ (fun z => res W₀ z * X₀ * res W₁ z * D * res W₀ z) := by
    rw [smul_sub, ← e1, ← e0, ← sectorInt_sub (F := fun z => res W₁ z * X₁ * res W₁ z)
      (G := fun z => res W₀ z * X₀ * res W₀ z) a1 a2 b1 b2]
    have pt : ∀ θ : ℝ, (∀ μ ∈ spectrum ℂ W₀, RayOK θ δ μ) → (∀ μ ∈ spectrum ℂ W₁, RayOK θ δ μ) →
        ∀ r : ℝ, 0 < r →
        res W₁ (r * exp (θ * I)) * X₁ * res W₁ (r * exp (θ * I)) -
          res W₀ (r * exp (θ * I)) * X₀ * res W₀ (r * exp (θ * I)) =
        res W₁ (r * exp (θ * I)) * (X₁ - X₀) * res W₁ (r * exp (θ * I)) -
          res W₁ (r * exp (θ * I)) * D * res W₀ (r * exp (θ * I)) * X₀ *
            res W₁ (r * exp (θ * I)) -
          res W₀ (r * exp (θ * I)) * X₀ * res W₁ (r * exp (θ * I)) * D *
            res W₀ (r * exp (θ * I)) := by
      intro θ k₀ k₁ r hr
      exact res_twiddle_diff
        (res_sub_res W₀ W₁ (rayOK_not_mem hδ hδπ k₀ hr.le) (rayOK_not_mem hδ hδπ k₁ hr.le))
    rw [sectorInt_congr (G := fun z => (res W₁ z * (X₁ - X₀) * res W₁ z -
        res W₁ z * D * res W₀ z * X₀ * res W₁ z) - res W₀ z * X₀ * res W₁ z * D * res W₀ z)
      (pt θ₁ (h₀.rayOK₁ hδ) (h₁.rayOK₁ hδ)) (pt θ₂ (h₀.rayOK₂ hδ) (h₁.rayOK₂ hδ))]
    rw [sectorInt_sub (F := fun z => res W₁ z * (X₁ - X₀) * res W₁ z -
        res W₁ z * D * res W₀ z * X₀ * res W₁ z)
      (G := fun z => res W₀ z * X₀ * res W₁ z * D * res W₀ z) (integrableOn_smul_sub c1 d1) (integrableOn_smul_sub c2 d2) f1 f2,
      sectorInt_sub (F := fun z => res W₁ z * (X₁ - X₀) * res W₁ z)
      (G := fun z => res W₁ z * D * res W₀ z * X₀ * res W₁ z) c1 c2 d1 d2]
  have n1 := norm_sector_two_le hδ W₁ W₁ (X₁ - X₀) h₁ h₁
  have n2 := norm_sector_three_le hδ W₁ W₀ W₁ D X₀ h₁ h₀ h₁
  have n3 := norm_sector_three_le hδ W₀ W₁ W₀ X₀ D h₀ h₁ h₀
  have hn : ‖(2 * Real.pi * I) • (twiddle σ₁ W₁ X₁ - twiddle σ₀ W₀ X₀)‖ ≤
      2 * Real.pi * ‖X₁ - X₀‖ / δ + 2 * (‖D‖ * ‖X₀‖) / (1 - Real.cos δ) +
        2 * (‖X₀‖ * ‖D‖) / (1 - Real.cos δ) := by
    rw [key]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add n1 n2)) n3)
  rw [norm_smul, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hπ.le] at hn
  set N := ‖twiddle σ₁ W₁ X₁ - twiddle σ₀ W₀ X₀‖
  have : N = (2 * Real.pi * N) / (2 * Real.pi) := by field_simp
  rw [this, div_le_iff₀ (by positivity)]
  calc 2 * Real.pi * N ≤ _ := hn
    _ = (‖X₁ - X₀‖ / δ + 2 * ‖D‖ * ‖X₀‖ / (Real.pi * (1 - Real.cos δ))) * (2 * Real.pi) := by
        field_simp
        ring

end Window

end QCertBench.DISCADIAB
