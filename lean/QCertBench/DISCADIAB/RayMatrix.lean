import QCertBench.DISCADIAB.Spectral
import QCertBench.DISCADIAB.Arcs

/-!
# DISCADIAB: sector integrals of resolvent products

`sectorInt θ₁ θ₂ F = ∫₀^∞ e^{iθ₁}F(re^{iθ₁})dr − ∫₀^∞ e^{iθ₂}F(re^{iθ₂})dr` is CAS22's contour
integral over `Γ_T(s, k)` in the limit `a → ∞` (App. B, Figs. 1, 2, 8): out along one ray, back along
the other. For resolvents `R'(z) = (W' − z)⁻¹`, `R(z) = (W − z)⁻¹` of normal matrices whose spectra
lie on the arcs,
`sectorInt (R' X R) = 2πi ∑_{μ, λ} (s(μ) − s(λ))/(μ − λ) E'_μ X E_λ` (`sectorInt_res_pair`).
Hence `P' − P = (2πi)⁻¹ sectorInt (R'(W' − W)R)` (CAS22 (B2)) and
`X̃ = (2πi)⁻¹ sectorInt (R X R)` (CAS22 (38)), and the norm bounds of CAS22 (B6), (B8).
-/

namespace QCertBench.DISCADIAB

open MeasureTheory Set Filter Topology Complex Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `∫₀^∞ e^{iθ} F(r e^{iθ}) dr`. -/
noncomputable def rayInt (θ : ℝ) (F : ℂ → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∫ r in Ioi (0 : ℝ), exp (θ * I) • F (r * exp (θ * I))

/-- The sector contour: out along `θ₁`, back along `θ₂`. -/
noncomputable def sectorInt (θ₁ θ₂ : ℝ) (F : ℂ → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  rayInt θ₁ F - rayInt θ₂ F

/-- A point of the unit circle at angular distance `≥ δ` from the ray `θ`. -/
def RayOK (θ δ : ℝ) (z : ℂ) : Prop := ∃ φ : ℝ, z = exp (φ * I) ∧ AngleOK θ δ φ

theorem onArc_rayOK {θ₁ θ₂ δ : ℝ} (h12 : θ₁ + δ ≤ θ₂ - δ) (h21 : θ₂ + δ ≤ θ₁ + 2 * Real.pi - δ)
    (hδ : 0 < δ) {z : ℂ} (hz : OnPArc θ₁ θ₂ δ z ∨ OnQArc θ₁ θ₂ δ z) :
    RayOK θ₁ δ z ∧ RayOK θ₂ δ z := by
  obtain ⟨φ, rfl, h1, h2⟩ := arc_angles h12 h21 hδ hz
  refine ⟨⟨φ, rfl, h1⟩, ⟨_, ?_, h2⟩⟩
  have hs : sArc θ₁ θ₂ δ (exp (φ * I)) = 0 ∨ sArc θ₁ θ₂ δ (exp (φ * I)) = 1 := by
    unfold sArc; split_ifs <;> simp
  rcases hs with h | h <;> rw [h]
  · simp
  · simp only [one_re, mul_one]
    rw [ofReal_add, add_mul, exp_add, show ((2 * Real.pi : ℝ) : ℂ) * I = 2 * Real.pi * I by
      push_cast; ring, exp_two_pi_mul_I, mul_one]

/-! ### Integrability and norms along a ray -/

theorem integrableOn_ray {θ : ℝ} {F : ℂ → Matrix ι ι ℂ} {g : ℝ → ℝ}
    (hF : ContinuousOn (fun r : ℝ => F (r * exp (θ * I))) (Ici 0)) (hg : IntegrableOn g (Ioi 0))
    (hle : ∀ r : ℝ, 0 < r → ‖F (r * exp (θ * I))‖ ≤ g r) :
    IntegrableOn (fun r : ℝ => exp (θ * I) • F (r * exp (θ * I))) (Ioi 0) :=
  integrableOn_Ioi_of_le (hF.const_smul (exp (θ * I))) hg fun r hr => by
    rw [norm_smul, norm_exp_ofReal_mul_I, one_mul]; exact hle r hr

theorem norm_rayInt_le {θ : ℝ} {F : ℂ → Matrix ι ι ℂ} {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (hle : ∀ r : ℝ, 0 < r → ‖F (r * exp (θ * I))‖ ≤ g r) :
    ‖rayInt θ F‖ ≤ ∫ r in Ioi (0 : ℝ), g r := by
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ hg ?_)
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_
    simp only [norm_smul, norm_exp_ofReal_mul_I, one_mul]
    exact hle r hr

theorem norm_sectorInt_le {θ₁ θ₂ : ℝ} {F : ℂ → Matrix ι ι ℂ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h1 : ∀ r : ℝ, 0 < r → ‖F (r * exp (θ₁ * I))‖ ≤ g r)
    (h2 : ∀ r : ℝ, 0 < r → ‖F (r * exp (θ₂ * I))‖ ≤ g r) :
    ‖sectorInt θ₁ θ₂ F‖ ≤ 2 * ∫ r in Ioi (0 : ℝ), g r := by
  unfold sectorInt
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_rayInt_le hg h1, norm_rayInt_le hg h2]

/-- Additivity, for integrands integrable on both rays. -/
theorem sectorInt_add {θ₁ θ₂ : ℝ} {F G : ℂ → Matrix ι ι ℂ}
    (hF1 : IntegrableOn (fun r : ℝ => exp (θ₁ * I) • F (r * exp (θ₁ * I))) (Ioi 0))
    (hF2 : IntegrableOn (fun r : ℝ => exp (θ₂ * I) • F (r * exp (θ₂ * I))) (Ioi 0))
    (hG1 : IntegrableOn (fun r : ℝ => exp (θ₁ * I) • G (r * exp (θ₁ * I))) (Ioi 0))
    (hG2 : IntegrableOn (fun r : ℝ => exp (θ₂ * I) • G (r * exp (θ₂ * I))) (Ioi 0)) :
    sectorInt θ₁ θ₂ (fun z => F z + G z) = sectorInt θ₁ θ₂ F + sectorInt θ₁ θ₂ G := by
  unfold sectorInt rayInt
  simp only [smul_add]
  rw [integral_add hF1 hG1, integral_add hF2 hG2]
  abel

theorem sectorInt_neg (θ₁ θ₂ : ℝ) (F : ℂ → Matrix ι ι ℂ) :
    sectorInt θ₁ θ₂ (fun z => -F z) = -sectorInt θ₁ θ₂ F := by
  unfold sectorInt rayInt
  simp only [smul_neg, integral_neg]
  abel

/-! ### Resolvents along a ray -/

section RayRes

variable {θ δ : ℝ} (W : Matrix ι ι ℂ) [IsStarNormal W]

theorem continuousOn_res_ray (h0 : 0 < δ) (h1 : δ < Real.pi)
    (hW : ∀ μ ∈ spectrum ℂ W, RayOK θ δ μ) :
    ContinuousOn (fun r : ℝ => res W (r * exp (θ * I))) (Ici 0) := by
  simp_rw [res_eq_sum]
  refine continuousOn_finsetSum _ fun μ hμ => ?_
  obtain ⟨φ, rfl, hφ⟩ := hW μ (mem_spec.mp hμ)
  have hc : ContinuousOn (fun r : ℝ => exp (φ * I) - (r : ℂ) * exp (θ * I)) (Ici 0) := by
    fun_prop
  exact (hc.inv₀ fun r hr => exp_sub_ray_ne h0 h1 hφ hr).smul continuousOn_const

theorem norm_res_ray_le (h0 : 0 < δ) (h1 : δ < Real.pi)
    (hW : ∀ μ ∈ spectrum ℂ W, RayOK θ δ μ) {r : ℝ} (hr : 0 ≤ r) :
    ‖res W (r * exp (θ * I))‖ ≤ 1 / √(qd (Real.cos δ) (Real.sin δ) r) := by
  refine norm_res_le W (Real.sqrt_pos.mpr (qd_angle_pos h0 h1 r)) fun μ hμ => ?_
  obtain ⟨φ, rfl, hφ⟩ := hW μ hμ
  exact norm_exp_sub_ray_ge h0.le hφ hr

end RayRes

/-! ### The two-resolvent integrand -/

/-- `R'(z) X R(z) = ∑_{μ, λ} (μ − z)⁻¹(λ − z)⁻¹ E'_μ X E_λ`. -/
theorem res_mul_res_eq_sum (W W' X : Matrix ι ι ℂ) [IsStarNormal W] [IsStarNormal W'] (z : ℂ) :
    res W' z * X * res W z = ∑ μ ∈ spec W', ∑ l ∈ spec W,
      ((μ - z)⁻¹ * (l - z)⁻¹) • (eproj W' μ * X * eproj W l) := by
  rw [res_eq_sum, res_eq_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem pairF_eq (θ : ℝ) (x y : ℂ) (r : ℝ) :
    exp (θ * I) * ((x - r * exp (θ * I))⁻¹ * (y - r * exp (θ * I))⁻¹) = pairF θ x y r := by
  unfold pairF; rw [div_eq_mul_inv, mul_inv]

theorem integrableOn_pairF' {θ δ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi) {x y : ℂ}
    (hx : RayOK θ δ x) (hy : RayOK θ δ y) : IntegrableOn (pairF θ x y) (Ioi 0) := by
  obtain ⟨φ, rfl, hφ⟩ := hx
  obtain ⟨ψ, rfl, hψ⟩ := hy
  exact integrableOn_pairF h0 h1 hφ hψ

/-- One ray of `R' X R`: `∑_{μ, λ} (∫ pairF) E'_μ X E_λ`. -/
theorem rayInt_res_pair {θ δ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi) (W W' X : Matrix ι ι ℂ)
    [IsStarNormal W] [IsStarNormal W'] (hW : ∀ μ ∈ spectrum ℂ W, RayOK θ δ μ)
    (hW' : ∀ μ ∈ spectrum ℂ W', RayOK θ δ μ) :
    rayInt θ (fun z => res W' z * X * res W z) = ∑ μ ∈ spec W', ∑ l ∈ spec W,
      (∫ r in Ioi (0 : ℝ), pairF θ μ l r) • (eproj W' μ * X * eproj W l) := by
  unfold rayInt
  simp_rw [res_mul_res_eq_sum W W' X, Finset.smul_sum, smul_smul, pairF_eq]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun l hl => ?_
      exact integral_smul_const _ _
    · intro l hl
      exact (integrableOn_pairF' h0 h1 (hW' μ (mem_spec.mp hμ)) (hW l (mem_spec.mp hl))).smul_const _
  · intro μ hμ
    refine integrable_finsetSum _ fun l hl => ?_
    exact (integrableOn_pairF' h0 h1 (hW' μ (mem_spec.mp hμ)) (hW l (mem_spec.mp hl))).smul_const _

/-- **The sector integral of `R' X R`** (the residue computation of CAS22 (19), (38), (B2)). -/
theorem sectorInt_res_pair {θ₁ θ₂ δ : ℝ} (h12 : θ₁ + δ ≤ θ₂ - δ)
    (h21 : θ₂ + δ ≤ θ₁ + 2 * Real.pi - δ) (hδ : 0 < δ) (W W' X : Matrix ι ι ℂ)
    [IsStarNormal W] [IsStarNormal W']
    (hW : ∀ μ ∈ spectrum ℂ W, OnPArc θ₁ θ₂ δ μ ∨ OnQArc θ₁ θ₂ δ μ)
    (hW' : ∀ μ ∈ spectrum ℂ W', OnPArc θ₁ θ₂ δ μ ∨ OnQArc θ₁ θ₂ δ μ) :
    sectorInt θ₁ θ₂ (fun z => res W' z * X * res W z) = ∑ μ ∈ spec W', ∑ l ∈ spec W,
      (2 * Real.pi * I * (sArc θ₁ θ₂ δ μ - sArc θ₁ θ₂ δ l) / (μ - l)) •
        (eproj W' μ * X * eproj W l) := by
  have hδπ : δ < Real.pi := by linarith [Real.pi_pos]
  unfold sectorInt
  rw [rayInt_res_pair hδ hδπ W W' X (fun μ hμ => (onArc_rayOK h12 h21 hδ (hW μ hμ)).1)
      (fun μ hμ => (onArc_rayOK h12 h21 hδ (hW' μ hμ)).1),
    rayInt_res_pair hδ hδπ W W' X (fun μ hμ => (onArc_rayOK h12 h21 hδ (hW μ hμ)).2)
      (fun μ hμ => (onArc_rayOK h12 h21 hδ (hW' μ hμ)).2),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [← sub_smul, sector_pairF h12 h21 hδ (hW' μ (mem_spec.mp hμ)) (hW l (mem_spec.mp hl))]

end QCertBench.DISCADIAB
