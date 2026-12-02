import QCertBench.QDETBAL.Exp

/-!
# QDETBAL: fixed points, the full-rank relation, approximate detailed balance

* `adjointForms`: Definition II.1's identity, (2.1), and `Tr[ρ𝓛†[O]] = Tr[𝓛[ρ]O]`.
* `gibbsFixedPoint`: CKBG23 Proposition II.1, by its proof (p. 15).
* `temmeFixedPoint`: TOVPV09's Lemma (fixed point) with trace preservation, by its proof (p. 22):
  `ℰ[σ] = ℰ_σ[I] = ℰ_σ†[I] = σ^{1/2}ℰ†[I]σ^{1/2} = σ`.
* `isDetailedBalance_iff`: for full-rank `ρ`, `𝒟† = 𝒟` exactly when `ℰ_ρ† = ℰ_ρ`, by conjugating
  with `Γ_{±1/4}`.
* `approxDetailedBalance`: Definition II.2's identities.
-/

namespace QCertBench.QDETBAL

open Matrix QCertBench.CPTP QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### `AdjointForms` -/

/-- (2.1): `(∑_j α_j A_j[·]B_j)† = ∑_j α_j* A_j†[·]B_j†`. -/
theorem hsAdjoint_sum_sandwich (r : ℕ) (α : Fin r → ℂ) (A B : Fin r → Matrix X X ℂ) :
    hsAdjoint (∑ j, α j • sandwich (A j) (B j)) = ∑ j, star (α j) • sandwich (A j)ᴴ (B j)ᴴ := by
  rw [hsAdjoint_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsAdjoint_smul, hsAdjoint_sandwich]

/-- `Tr[ρ𝓛†[O]] = Tr[𝓛[ρ]O]` for `ρ ⪰ 0` when `𝓛` maps Hermitian matrices to Hermitian ones. -/
theorem trace_mul_hsAdjoint {L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ}
    (hL : ∀ M : Matrix X X ℂ, M.IsHermitian → (L M).IsHermitian) {ρ : Matrix X X ℂ}
    (hρ : ρ.PosSemidef) (O : Matrix X X ℂ) : trace (ρ * hsAdjoint L O) = trace (L ρ * O) := by
  have h1 : HELSTROM.hsInner ρ (hsAdjoint L O) = trace (ρ * hsAdjoint L O) := by
    rw [HELSTROM.hsInner, hρ.isHermitian.eq]
  have h2 : HELSTROM.hsInner (L ρ) O = trace (L ρ * O) := by
    rw [HELSTROM.hsInner, (hL ρ hρ.isHermitian).eq]
  rw [← h1, ← h2, hsInner_apply_hsAdjoint]

theorem adjointForms : AdjointForms.{u} := by
  intro X _ _
  exact ⟨fun ρ L _ _ => hsAdjoint_discriminant ρ L, hsAdjoint_sum_sandwich,
    fun L hL ρ O hρ => trace_mul_hsAdjoint hL hρ O⟩

/-! ### Proposition II.1 -/

/-- `ρ^{1/4} ρ^{1/2} ρ^{1/4} = ρ` and `ρ^{−1/4} ρ^{1/2} ρ^{−1/4} = I` for `ρ ≻ 0`. -/
theorem mpow_quarter_half {ρ : Matrix X X ℂ} (hρ : ρ.PosDef) :
    mpow ρ (1 / 4) * mpow ρ (1 / 2) * mpow ρ (1 / 4) = ρ ∧
      mpow ρ (-(1 / 4)) * mpow ρ (1 / 2) * mpow ρ (-(1 / 4)) = 1 := by
  rw [mpow_mul_mul hρ, mpow_mul_mul hρ]
  refine ⟨?_, ?_⟩
  · rw [show (1 / 4 : ℝ) + 1 / 2 + 1 / 4 = 1 by norm_num, mpow_one hρ.isHermitian]
  · rw [show (-(1 / 4) : ℝ) + 1 / 2 + -(1 / 4) = 0 by norm_num, mpow_zero hρ.isHermitian]

/-- `ρ^{1/4} (ρ^{−1/4} Y ρ^{−1/4}) ρ^{1/4} = Y` for `ρ ≻ 0`. -/
theorem mpow_unsandwich {ρ : Matrix X X ℂ} (hρ : ρ.PosDef) (Y : Matrix X X ℂ) :
    mpow ρ (1 / 4) * (mpow ρ (-(1 / 4)) * Y * mpow ρ (-(1 / 4))) * mpow ρ (1 / 4) = Y := by
  have e : mpow ρ (1 / 4) * (mpow ρ (-(1 / 4)) * Y * mpow ρ (-(1 / 4))) * mpow ρ (1 / 4) =
      (mpow ρ (1 / 4) * mpow ρ (-(1 / 4))) * Y * (mpow ρ (-(1 / 4)) * mpow ρ (1 / 4)) := by
    simp only [Matrix.mul_assoc]
  rw [e, mpow_mul hρ, mpow_mul hρ, show (1 / 4 : ℝ) + -(1 / 4) = 0 by norm_num,
    show (-(1 / 4) : ℝ) + 1 / 4 = 0 by norm_num, mpow_zero hρ.isHermitian, Matrix.one_mul,
    Matrix.mul_one]

/-- **CKBG23 Proposition II.1.** -/
theorem gibbsFixedPoint_of {ρ : Matrix X X ℂ} {L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ}
    (hgen : GeneratesTracePreserving L) (hdb : IsDetailedBalance ρ L) :
    L ρ = 0 ∧ discriminant ρ L (mpow ρ (1 / 2)) = 0 := by
  obtain ⟨-, hpd, hsa⟩ := hdb
  have h1 : hsAdjoint L 1 = 0 := (generatesTracePreserving_iff L).1 hgen
  obtain ⟨hq1, hq2⟩ := mpow_quarter_half hpd
  -- `𝒟[√ρ] = 𝒟†[√ρ] = ρ^{1/4} 𝓛†[I] ρ^{1/4} = 0`
  have hD : discriminant ρ L (mpow ρ (1 / 2)) = 0 := by
    rw [← hsa, hsAdjoint_discriminant]
    simp only [LinearMap.comp_apply, gam, sandwich_apply]
    rw [hq2, h1, Matrix.mul_zero, Matrix.zero_mul]
  refine ⟨?_, hD⟩
  -- `𝒟[√ρ] = ρ^{−1/4} 𝓛[ρ] ρ^{−1/4}`
  have h2 : mpow ρ (-(1 / 4)) * L ρ * mpow ρ (-(1 / 4)) = 0 := by
    have h := hD
    simp only [discriminant_eq, LinearMap.comp_apply, gam, sandwich_apply] at h
    rwa [hq1] at h
  rw [← mpow_unsandwich hpd (L ρ), h2, Matrix.mul_zero, Matrix.zero_mul]

theorem gibbsFixedPoint : GibbsFixedPoint.{u} := fun _ _ _ _ _ hgen hdb =>
  gibbsFixedPoint_of hgen hdb

theorem traceGenerator : TraceGenerator.{u} := fun _ _ _ L => generatesTracePreserving_iff L

/-! ### TOVPV09's Lemma (fixed point) -/

/-- **TOVPV09 §6, Lemma (fixed point)**, with trace preservation (QDETBAL-1). Complete positivity is
not used beyond what the statement assumes. -/
theorem temmeFixedPoint_of {σ : Matrix X X ℂ} {E : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ}
    (hE : IsTracePreserving E) (hq : IsQuantumDetailedBalance σ E) : E σ = σ := by
  obtain ⟨hd, hsa⟩ := hq
  have hsq := mpow_half_mul_self hd.1
  calc E σ = inducedMap σ E 1 := by
        rw [inducedMap_eq, LinearMap.comp_apply, gam, sandwich_apply, Matrix.mul_one, hsq]
    _ = hsAdjoint (inducedMap σ E) 1 := by rw [hsa]
    _ = σ := by
        rw [hsAdjoint_inducedMap, LinearMap.comp_apply, hsAdjoint_one_of_tp hE, gam,
          sandwich_apply, Matrix.mul_one, hsq]

theorem temmeFixedPoint : TemmeFixedPoint.{u} := fun _ _ _ _ _ _ _ _ hE hq =>
  temmeFixedPoint_of hE hq

/-! ### The two definitions agree for full-rank states -/

/-- `Γ_a (Γ_b T Γ_c) Γ_d = Γ_{a+b} T Γ_{c+d}` for `ρ ≻ 0`. -/
theorem gam_conj {ρ : Matrix X X ℂ} (hρ : ρ.PosDef) (a b c d : ℝ)
    (T : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    gam ρ a ∘ₗ (gam ρ b ∘ₗ T ∘ₗ gam ρ c) ∘ₗ gam ρ d = gam ρ (a + b) ∘ₗ T ∘ₗ gam ρ (c + d) := by
  rw [← gam_comp hρ a b, ← gam_comp hρ c d]
  simp only [LinearMap.comp_assoc]

/-- **Relation, part 1**: for full-rank `ρ`, `𝒟(ρ, 𝓛)† = 𝒟(ρ, 𝓛)` exactly when `ℰ_ρ† = ℰ_ρ` with
`ℰ = 𝓛`. -/
theorem isDetailedBalance_iff {ρ : Matrix X X ℂ} (hρ : ρ.PosDef)
    (L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    IsDetailedBalance ρ L ↔ IsQuantumDetailedBalance ρ L := by
  have hH := hρ.isHermitian
  have hz : gam ρ 0 = LinearMap.id := gam_zero hH
  -- `𝒟† = Γ_{1/4} 𝓛† Γ_{−1/4}`, `𝒟 = Γ_{−1/4} 𝓛 Γ_{1/4}`, `ℰ_ρ† = Γ_{1/2} 𝓛†`, `ℰ_ρ = 𝓛 Γ_{1/2}`
  have key : (gam ρ (1 / 4) ∘ₗ hsAdjoint L ∘ₗ gam ρ (-(1 / 4)) =
      gam ρ (-(1 / 4)) ∘ₗ L ∘ₗ gam ρ (1 / 4)) ↔
      (gam ρ (1 / 2) ∘ₗ hsAdjoint L = L ∘ₗ gam ρ (1 / 2)) := by
    constructor
    · intro h
      have h' := congrArg (fun T => gam ρ (1 / 4) ∘ₗ T ∘ₗ gam ρ (1 / 4)) h
      rw [gam_conj hρ, gam_conj hρ, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
        show (-(1 / 4) : ℝ) + 1 / 4 = 0 by norm_num, show (1 / 4 : ℝ) + -(1 / 4) = 0 by norm_num,
        hz, LinearMap.comp_id, LinearMap.id_comp] at h'
      exact h'
    · intro h
      have h' := congrArg (fun T => gam ρ (-(1 / 4)) ∘ₗ T ∘ₗ gam ρ (-(1 / 4))) h
      have e1 : gam ρ (-(1 / 4)) ∘ₗ (gam ρ (1 / 2) ∘ₗ hsAdjoint L) ∘ₗ gam ρ (-(1 / 4)) =
          gam ρ (1 / 4) ∘ₗ hsAdjoint L ∘ₗ gam ρ (-(1 / 4)) := by
        rw [LinearMap.comp_assoc, gam_comp_assoc hρ, show (-(1 / 4) : ℝ) + 1 / 2 = 1 / 4 by norm_num]
      have e2 : gam ρ (-(1 / 4)) ∘ₗ (L ∘ₗ gam ρ (1 / 2)) ∘ₗ gam ρ (-(1 / 4)) =
          gam ρ (-(1 / 4)) ∘ₗ L ∘ₗ gam ρ (1 / 4) := by
        rw [LinearMap.comp_assoc, gam_comp hρ, show (1 / 2 : ℝ) + -(1 / 4) = 1 / 4 by norm_num]
      rw [e1, e2] at h'
      exact h'
  constructor
  · rintro ⟨hd, -, hsa⟩
    refine ⟨hd, ?_⟩
    rw [hsAdjoint_inducedMap, inducedMap_eq]
    rw [hsAdjoint_discriminant, discriminant_eq] at hsa
    exact key.1 hsa
  · rintro ⟨hd, hsa⟩
    refine ⟨hd, hρ, ?_⟩
    rw [hsAdjoint_inducedMap, inducedMap_eq] at hsa
    rw [hsAdjoint_discriminant, discriminant_eq]
    exact key.2 hsa

/-! ### Definition II.2 -/

omit [DecidableEq X] in
/-- `‖c𝒯‖_{2−2} = |c| ‖𝒯‖_{2−2}`. -/
theorem norm22_smul (c : ℂ) (T : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    norm22 (c • T) = ‖c‖ * norm22 T := by
  unfold norm22
  rw [LinearMap.smul_comp, LinearMap.comp_smul, map_smul, norm_smul]

omit [DecidableEq X] in
/-- `‖𝒯‖_{2−2} = 0` exactly when `𝒯 = 0`. -/
theorem norm22_eq_zero_iff (T : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) : norm22 T = 0 ↔ T = 0 := by
  unfold norm22
  rw [norm_eq_zero, LinearEquiv.map_eq_zero_iff]
  constructor
  · intro h
    ext1 M
    have h1 := LinearMap.congr_fun h (hsVec M)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.zero_apply, LinearEquiv.map_eq_zero_iff] at h1
    rw [h1, LinearMap.zero_apply]
  · rintro rfl
    simp

omit [DecidableEq X] in
theorem norm22_nonneg (T : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) : 0 ≤ norm22 T :=
  norm_nonneg _

theorem approxDetailedBalance : ApproxDetailedBalance.{u} := by
  intro X _ _ ρ L
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hermPart, antiHermPart]
    module
  · simp only [hermPart, antiHermPart]
    module
  · rw [antiHermPart, norm22_smul]
    norm_num
  · constructor
    · rintro ⟨hd, hpd, hle⟩
      refine ⟨hd, hpd, ?_⟩
      have h0 : norm22 (antiHermPart ρ L) = 0 := le_antisymm hle (norm22_nonneg _)
      rw [norm22_eq_zero_iff, antiHermPart, smul_eq_zero] at h0
      rcases h0 with h | h
      · norm_num at h
      · exact sub_eq_zero.1 h |>.symm
    · rintro ⟨hd, hpd, hsa⟩
      refine ⟨hd, hpd, ?_⟩
      rw [antiHermPart, hsa, sub_self, smul_zero, (norm22_eq_zero_iff 0).2 rfl]

end

end QCertBench.QDETBAL
