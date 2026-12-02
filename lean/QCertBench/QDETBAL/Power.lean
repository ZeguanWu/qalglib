import QCertBench.QDETBAL.Statement
import QCertBench.CPTP.Basic
import QCertBench.FIDELITY.Basic

/-!
# QDETBAL: matrix powers, sandwiches and Hilbert–Schmidt adjoints

`mpow` algebra on positive definite matrices (`ρ^s ρ^t = ρ^{s+t}`, `ρ^0 = I`, `ρ^1 = ρ`), the
superoperators `Γ_s = ρ^s · ρ^s`, and the rules for item CPTP's `hsAdjoint`: sandwiches, sums,
scalars, composition, involution. The first part of `AdjointForms` is `hsAdjoint_discriminant`.
-/

namespace QCertBench.QDETBAL

open Matrix QCertBench.CPTP QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Matrix powers -/

theorem mpow_conjTranspose (ρ : Matrix X X ℂ) (s : ℝ) : (mpow ρ s)ᴴ = mpow ρ s := by
  have h : IsSelfAdjoint (mpow ρ s) := cfc_predicate _ _
  exact h

theorem spectrum_pos {ρ : Matrix X X ℂ} (hρ : ρ.PosDef) : ∀ x ∈ spectrum ℝ ρ, 0 < x := by
  intro x hx
  rw [hρ.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hρ.eigenvalues_pos i

theorem continuousOn_rpow_spectrum {ρ : Matrix X X ℂ} (hρ : ρ.PosDef) (u : ℝ) :
    ContinuousOn (fun x : ℝ => x ^ u) (spectrum ℝ ρ) := fun x hx =>
  (Real.continuousAt_rpow_const x u (Or.inl (spectrum_pos hρ x hx).ne')).continuousWithinAt

/-- `ρ^s ρ^t = ρ^{s+t}` for `ρ ≻ 0`. -/
theorem mpow_mul {ρ : Matrix X X ℂ} (hρ : ρ.PosDef) (s t : ℝ) :
    mpow ρ s * mpow ρ t = mpow ρ (s + t) := by
  unfold mpow
  rw [← cfc_mul _ _ ρ (continuousOn_rpow_spectrum hρ s) (continuousOn_rpow_spectrum hρ t)]
  refine cfc_congr fun x hx => ?_
  rw [Real.rpow_add (spectrum_pos hρ x hx)]

/-- `ρ^0 = I`. -/
theorem mpow_zero {ρ : Matrix X X ℂ} (hρ : ρ.IsHermitian) : mpow ρ 0 = 1 := by
  unfold mpow
  simp only [Real.rpow_zero]
  exact cfc_const_one ℝ ρ hρ.isSelfAdjoint

/-- `ρ^1 = ρ`. -/
theorem mpow_one {ρ : Matrix X X ℂ} (hρ : ρ.IsHermitian) : mpow ρ 1 = ρ := by
  unfold mpow
  simp only [Real.rpow_one]
  exact cfc_id' ℝ ρ hρ.isSelfAdjoint

/-- `ρ^{1/2}` is the square root `cfc Real.sqrt`. -/
theorem mpow_half (ρ : Matrix X X ℂ) : mpow ρ (1 / 2) = cfc Real.sqrt ρ := by
  unfold mpow
  congr 1
  funext x
  exact (Real.sqrt_eq_rpow x).symm

/-- `ρ^{1/2} ρ^{1/2} = ρ` for `ρ ⪰ 0`. -/
theorem mpow_half_mul_self {ρ : Matrix X X ℂ} (hρ : ρ.PosSemidef) :
    mpow ρ (1 / 2) * mpow ρ (1 / 2) = ρ := by
  rw [mpow_half]
  exact FIDELITY.sqrt_mul_sqrt hρ

/-- `ρ^a ρ^b ρ^c = ρ^{a+b+c}` for `ρ ≻ 0`. -/
theorem mpow_mul_mul {ρ : Matrix X X ℂ} (hρ : ρ.PosDef) (a b c : ℝ) :
    mpow ρ a * mpow ρ b * mpow ρ c = mpow ρ (a + b + c) := by
  rw [mpow_mul hρ, mpow_mul hρ]

/-! ### Sandwiches -/

omit [DecidableEq X] in
theorem sandwich_apply (A B M : Matrix X X ℂ) : sandwich A B M = A * M * B :=
  rfl

omit [DecidableEq X] in
theorem sandwich_comp (A B C D : Matrix X X ℂ) :
    sandwich A B ∘ₗ sandwich C D = sandwich (A * C) (D * B) := by
  ext1 M
  simp only [LinearMap.comp_apply, sandwich_apply, Matrix.mul_assoc]

theorem sandwich_one : sandwich (1 : Matrix X X ℂ) 1 = LinearMap.id := by
  ext1 M
  simp [sandwich_apply]

/-- `Γ_s = ρ^s · ρ^s`. -/
abbrev gam (ρ : Matrix X X ℂ) (s : ℝ) : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ :=
  sandwich (mpow ρ s) (mpow ρ s)

theorem gam_comp {ρ : Matrix X X ℂ} (hρ : ρ.PosDef) (s t : ℝ) :
    gam ρ s ∘ₗ gam ρ t = gam ρ (s + t) := by
  rw [sandwich_comp, mpow_mul hρ, mpow_mul hρ, add_comm t s]

theorem gam_zero {ρ : Matrix X X ℂ} (hρ : ρ.IsHermitian) : gam ρ 0 = LinearMap.id := by
  rw [gam, mpow_zero hρ, sandwich_one]

theorem gam_comp_assoc {ρ : Matrix X X ℂ} (hρ : ρ.PosDef) (s t : ℝ)
    (T : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    gam ρ s ∘ₗ (gam ρ t ∘ₗ T) = gam ρ (s + t) ∘ₗ T := by
  rw [← LinearMap.comp_assoc, gam_comp hρ]

theorem discriminant_eq (ρ : Matrix X X ℂ) (L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    discriminant ρ L = gam ρ (-(1 / 4)) ∘ₗ L ∘ₗ gam ρ (1 / 4) :=
  rfl

theorem inducedMap_eq (σ : Matrix X X ℂ) (E : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    inducedMap σ E = E ∘ₗ gam σ (1 / 2) :=
  rfl

/-! ### The Hilbert–Schmidt inner product -/

omit [DecidableEq X] in
theorem hsInner_star (A B : Matrix X X ℂ) :
    star (HELSTROM.hsInner A B) = HELSTROM.hsInner B A := by
  simp only [HELSTROM.hsInner]
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

omit [DecidableEq X] in
theorem hsInner_add_left (A B M : Matrix X X ℂ) :
    HELSTROM.hsInner (A + B) M = HELSTROM.hsInner A M + HELSTROM.hsInner B M := by
  simp only [HELSTROM.hsInner, conjTranspose_add, Matrix.add_mul, trace_add]

omit [DecidableEq X] in
theorem hsInner_add_right (A M N : Matrix X X ℂ) :
    HELSTROM.hsInner A (M + N) = HELSTROM.hsInner A M + HELSTROM.hsInner A N := by
  simp only [HELSTROM.hsInner, Matrix.mul_add, trace_add]

omit [DecidableEq X] in
theorem hsInner_smul_left (c : ℂ) (A M : Matrix X X ℂ) :
    HELSTROM.hsInner (c • A) M = star c * HELSTROM.hsInner A M := by
  simp only [HELSTROM.hsInner, conjTranspose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]

omit [DecidableEq X] in
theorem hsInner_smul_right (c : ℂ) (A M : Matrix X X ℂ) :
    HELSTROM.hsInner A (c • M) = c * HELSTROM.hsInner A M := by
  simp only [HELSTROM.hsInner, Matrix.mul_smul, trace_smul, smul_eq_mul]

omit [DecidableEq X] in
theorem hsInner_sum_left {ι : Type*} (s : Finset ι) (A : ι → Matrix X X ℂ) (M : Matrix X X ℂ) :
    HELSTROM.hsInner (∑ i ∈ s, A i) M = ∑ i ∈ s, HELSTROM.hsInner (A i) M := by
  simp only [HELSTROM.hsInner, conjTranspose_sum, Matrix.sum_mul, trace_sum]

omit [DecidableEq X] in
theorem hsInner_sum_right {ι : Type*} (s : Finset ι) (A : Matrix X X ℂ) (M : ι → Matrix X X ℂ) :
    HELSTROM.hsInner A (∑ i ∈ s, M i) = ∑ i ∈ s, HELSTROM.hsInner A (M i) := by
  simp only [HELSTROM.hsInner, Matrix.mul_sum, trace_sum]

theorem hsInner_one_left (M : Matrix X X ℂ) : HELSTROM.hsInner 1 M = trace M := by
  simp [HELSTROM.hsInner]

/-! ### Adjoints -/

/-- A map `Ψ` with `⟨Ψ N, M⟩ = ⟨N, Φ M⟩` for all `N`, `M` is `Φ†` (item CPTP's `AdjointMap`). -/
theorem hsAdjoint_eq_of {Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ}
    (h : ∀ N M : Matrix X X ℂ, HELSTROM.hsInner (Ψ N) M = HELSTROM.hsInner N (Φ M)) :
    hsAdjoint Φ = Ψ :=
  ((adjointMap X X Φ).2 Ψ h).symm

theorem hsInner_hsAdjoint' (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) (N M : Matrix X X ℂ) :
    HELSTROM.hsInner (hsAdjoint Φ N) M = HELSTROM.hsInner N (Φ M) :=
  hsInner_hsAdjoint Φ N M

theorem hsInner_apply_hsAdjoint (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) (N M : Matrix X X ℂ) :
    HELSTROM.hsInner (Φ N) M = HELSTROM.hsInner N (hsAdjoint Φ M) := by
  rw [← hsInner_star, ← hsInner_hsAdjoint, hsInner_star]

theorem hsAdjoint_hsAdjoint (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) : hsAdjoint (hsAdjoint Φ) = Φ :=
  hsAdjoint_eq_of fun N M => hsInner_apply_hsAdjoint Φ N M

theorem hsAdjoint_sandwich (A B : Matrix X X ℂ) : hsAdjoint (sandwich A B) = sandwich Aᴴ Bᴴ := by
  refine hsAdjoint_eq_of fun N M => ?_
  simp only [sandwich_apply, HELSTROM.hsInner, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  rw [trace_mul_comm B]
  simp only [Matrix.mul_assoc]

theorem hsAdjoint_comp (Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    hsAdjoint (Φ ∘ₗ Ψ) = hsAdjoint Ψ ∘ₗ hsAdjoint Φ :=
  hsAdjoint_eq_of fun N M => by
    simp only [LinearMap.comp_apply, hsInner_hsAdjoint]

theorem hsAdjoint_add (Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    hsAdjoint (Φ + Ψ) = hsAdjoint Φ + hsAdjoint Ψ :=
  hsAdjoint_eq_of fun N M => by
    simp only [LinearMap.add_apply, hsInner_add_left, hsInner_add_right, hsInner_hsAdjoint]

theorem hsAdjoint_sub (Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    hsAdjoint (Φ - Ψ) = hsAdjoint Φ - hsAdjoint Ψ := by
  have h := hsAdjoint_add (Φ - Ψ) Ψ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem hsAdjoint_smul (c : ℂ) (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    hsAdjoint (c • Φ) = star c • hsAdjoint Φ :=
  hsAdjoint_eq_of fun N M => by
    simp only [LinearMap.smul_apply, hsInner_smul_left, hsInner_smul_right, hsInner_hsAdjoint,
      star_star]

theorem hsAdjoint_sum {ι : Type*} (s : Finset ι) (Φ : ι → Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    hsAdjoint (∑ i ∈ s, Φ i) = ∑ i ∈ s, hsAdjoint (Φ i) :=
  hsAdjoint_eq_of fun N M => by
    simp only [LinearMap.sum_apply, hsInner_sum_left, hsInner_sum_right,
      hsInner_hsAdjoint]

/-- `Γ_s† = Γ_s`. -/
theorem hsAdjoint_gam (ρ : Matrix X X ℂ) (s : ℝ) : hsAdjoint (gam ρ s) = gam ρ s := by
  rw [gam, hsAdjoint_sandwich, mpow_conjTranspose]

/-- **Definition II.1's displayed identity**:
`𝒟(ρ, 𝓛)† = ρ^{1/4} 𝓛†[ρ^{−1/4} · ρ^{−1/4}] ρ^{1/4}`. -/
theorem hsAdjoint_discriminant (ρ : Matrix X X ℂ) (L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    hsAdjoint (discriminant ρ L) = gam ρ (1 / 4) ∘ₗ hsAdjoint L ∘ₗ gam ρ (-(1 / 4)) := by
  rw [discriminant_eq, hsAdjoint_comp, hsAdjoint_comp, hsAdjoint_gam, hsAdjoint_gam,
    LinearMap.comp_assoc]

/-- `ℰ_σ† = Γ_{1/2} ℰ†`. -/
theorem hsAdjoint_inducedMap (σ : Matrix X X ℂ) (E : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    hsAdjoint (inducedMap σ E) = gam σ (1 / 2) ∘ₗ hsAdjoint E := by
  rw [inducedMap_eq, hsAdjoint_comp, hsAdjoint_gam]

/-- `𝓛†[I] = 0` exactly when `Tr 𝓛[M] = 0` for all `M`. -/
theorem hsAdjoint_one_eq_zero_iff (L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    hsAdjoint L 1 = 0 ↔ ∀ M, trace (L M) = 0 := by
  constructor
  · intro h M
    rw [← hsInner_one_left, ← hsInner_hsAdjoint, h]
    simp [HELSTROM.hsInner]
  · intro h
    refine eq_of_hsInner_eq fun M => ?_
    rw [hsInner_hsAdjoint, hsInner_one_left, h]
    simp [HELSTROM.hsInner]

/-- A trace-preserving `ℰ` has `ℰ†[I] = I`. -/
theorem hsAdjoint_one_of_tp {E : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ} (hE : IsTracePreserving E) :
    hsAdjoint E 1 = 1 :=
  eq_of_hsInner_eq fun M => by
    rw [hsInner_hsAdjoint, hsInner_one_left, hsInner_one_left, hE]

/-- A self-adjoint superoperator has a symmetric form. -/
theorem hsAdjoint_eq_self_iff (T : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    hsAdjoint T = T ↔
      ∀ N M : Matrix X X ℂ, HELSTROM.hsInner (T N) M = HELSTROM.hsInner N (T M) := by
  constructor
  · intro h N M
    conv_lhs => rw [← h]
    rw [hsInner_hsAdjoint]
  · exact fun h => hsAdjoint_eq_of h

end

end QCertBench.QDETBAL
