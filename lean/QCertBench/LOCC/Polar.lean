import QCertBench.LOCC.Thm13
import QCertBench.FIDELITY.Basic

/-!
# LOCC: the polar decomposition (12.161) and the freedom in purifications (Exercise 2.81)

* `exists_polar_right`: `A = √(AA†) V` with `V` unitary, from item SVD's left polar decomposition (NC Theorem 2.3)
  applied to `A†`. With `A = M_j √ρ_ψ` this is NC's step "Polar decomposing `M_j √ρ_ψ`" (12.161), and
  `polar_conj` gives (12.162): `√ρ M_j†M_j √ρ = V_j†(M_j ρ M_j†)V_j`.
* `exists_unitary_of_gram_eq`: **NC Exercise 2.81** (freedom in purifications), proved here as a local derivation (R8):
  if `X₁†X₁ = X₂†X₂`, then `X₁ = U X₂` for a unitary `U`. The map `X₂x ↦ X₁x` is a well-defined isometry from the
  range of `X₂`; Mathlib's `LinearIsometry.extend` extends it to a unitary.
-/

namespace QCertBench.LOCC

open Matrix QCertBench.FIDELITY
open scoped InnerProductSpace ComplexOrder

noncomputable section

section

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- `A = √(AA†) V` with `V` unitary. -/
lemma exists_polar_right (A : Matrix n n ℂ) :
    ∃ V ∈ unitaryGroup n ℂ, A = cfc Real.sqrt (A * Aᴴ) * V := by
  obtain ⟨S, hS, hA⟩ := SVD.exists_polar Aᴴ
  refine ⟨Sᴴ, conjTranspose_mem hS, ?_⟩
  have hP : (A * Aᴴ).PosSemidef := posSemidef_self_mul_conjTranspose A
  have h := congrArg conjTranspose hA
  rw [conjTranspose_conjTranspose, conjTranspose_mul, sqrt_conjTranspose hP] at h
  exact h

/-- **(12.161)–(12.162)**: for Hermitian `R` (`R = √ρ`), `R M†M R = V†(M R R M†)V` for a unitary `V`. -/
lemma polar_conj (M R : Matrix n n ℂ) (hR : Rᴴ = R) :
    ∃ V ∈ unitaryGroup n ℂ, R * Mᴴ * M * R = Vᴴ * (M * (R * R) * Mᴴ) * V := by
  obtain ⟨V, hV, hA⟩ := exists_polar_right (M * R)
  have hX : M * R * (M * R)ᴴ = M * (R * R) * Mᴴ := by
    rw [conjTranspose_mul, hR]
    simp only [Matrix.mul_assoc]
  have hP : (M * (R * R) * Mᴴ).PosSemidef := hX ▸ posSemidef_self_mul_conjTranspose (M * R)
  refine ⟨V, hV, ?_⟩
  calc R * Mᴴ * M * R = (M * R)ᴴ * (M * R) := by
        rw [conjTranspose_mul, hR]
        simp only [Matrix.mul_assoc]
    _ = (cfc Real.sqrt (M * (R * R) * Mᴴ) * V)ᴴ * (cfc Real.sqrt (M * (R * R) * Mᴴ) * V) := by
        rw [← hX, ← hA]
    _ = Vᴴ * (cfc Real.sqrt (M * (R * R) * Mᴴ) * cfc Real.sqrt (M * (R * R) * Mᴴ)) * V := by
        rw [conjTranspose_mul, sqrt_conjTranspose hP]
        simp only [Matrix.mul_assoc]
    _ = Vᴴ * (M * (R * R) * Mᴴ) * V := by rw [sqrt_mul_sqrt hP]

/-- **NC Exercise 2.81** (freedom in purifications), in matrix form: if `X₁†X₁ = X₂†X₂`, then `X₁ = U X₂` for a
unitary `U`. -/
theorem exists_unitary_of_gram_eq {X₁ X₂ : Matrix n m ℂ} (h : X₁ᴴ * X₁ = X₂ᴴ * X₂) :
    ∃ U ∈ unitaryGroup n ℂ, X₁ = U * X₂ := by
  set T₁ := Matrix.toEuclideanLin X₁ with hT₁
  set T₂ := Matrix.toEuclideanLin X₂ with hT₂
  have hinner : ∀ x y, ⟪T₁ x, T₁ y⟫_ℂ = ⟪T₂ x, T₂ y⟫_ℂ := by
    intro x y
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
      ← TRACEDIST.toEuclideanLin_conjTranspose_mul_self, h, TRACEDIST.toEuclideanLin_conjTranspose_mul_self,
      LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  have hnorm : ∀ x, ‖T₁ x‖ = ‖T₂ x‖ := fun x => by
    have h1 := hinner x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖T₁ x‖ ^ 2 = ‖T₂ x‖ ^ 2 := by exact_mod_cast h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  have hker : LinearMap.ker T₂ ≤ LinearMap.ker T₁ := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← norm_eq_zero, hnorm, hx, norm_zero]
  -- the isometry `T₂ x ↦ T₁ x` on the range of `T₂`
  let L₀ : LinearMap.range T₂ →ₗ[ℂ] EuclideanSpace ℂ n :=
    ((LinearMap.ker T₂).liftQ T₁ hker).comp T₂.quotKerEquivRange.symm.toLinearMap
  have hL₀ : ∀ x, L₀ ⟨T₂ x, LinearMap.mem_range_self T₂ x⟩ = T₁ x := by
    intro x
    simp only [L₀, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let L : LinearMap.range T₂ →ₗᵢ[ℂ] EuclideanSpace ℂ n :=
    { toLinearMap := L₀
      norm_map' := fun s => by
        obtain ⟨_, x, rfl⟩ := s
        show ‖L₀ ⟨T₂ x, LinearMap.mem_range_self T₂ x⟩‖ = ‖T₂ x‖
        rw [hL₀, hnorm] }
  set U' := L.extend with hU'def
  have hU' : ∀ x, U' (T₂ x) = T₁ x := fun x =>
    (LinearIsometry.extend_apply L ⟨T₂ x, LinearMap.mem_range_self T₂ x⟩).trans (hL₀ x)
  set U : Matrix n n ℂ := Matrix.toEuclideanLin.symm U'.toLinearMap with hUdef
  have hU : Matrix.toEuclideanLin U = U'.toLinearMap := LinearEquiv.apply_symm_apply _ _
  refine ⟨U, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    apply Matrix.toEuclideanLin.injective
    refine LinearMap.ext fun y => ?_
    rw [TRACEDIST.toEuclideanLin_conjTranspose_mul_self, LinearMap.comp_apply]
    apply ext_inner_left ℂ
    intro x
    rw [LinearMap.adjoint_inner_right, hU, LinearIsometry.coe_toLinearMap, LinearIsometry.inner_map_map]
    rw [show Matrix.toEuclideanLin (1 : Matrix n n ℂ) y = y from SVD.toEuclideanLin_one_apply y]
  · apply Matrix.toEuclideanLin.injective
    refine LinearMap.ext fun x => ?_
    rw [SVD.toEuclideanLin_mul_apply, hU, LinearIsometry.coe_toLinearMap, hU']

/-- Exercise 2.81 for coefficient matrices: if `C₁C₁† = C₂C₂†`, then `C₁ = C₂ W` for a unitary `W` (on `B`). -/
theorem exists_unitary_of_mul_conjTranspose_eq {C₁ C₂ : Matrix m n ℂ} (h : C₁ * C₁ᴴ = C₂ * C₂ᴴ) :
    ∃ W ∈ unitaryGroup n ℂ, C₁ = C₂ * W := by
  obtain ⟨U, hU, hX⟩ := exists_unitary_of_gram_eq (X₁ := C₁ᴴ) (X₂ := C₂ᴴ)
    (by rw [conjTranspose_conjTranspose, conjTranspose_conjTranspose]; exact h)
  refine ⟨Uᴴ, conjTranspose_mem hU, ?_⟩
  have := congrArg conjTranspose hX
  rwa [conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose] at this

end

end

end QCertBench.LOCC
