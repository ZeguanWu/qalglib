import QCertBench.SVROBUST.Space

/-!
# SVROBUST: a unitary with two given contractions as blocks

GSLW's proof of Lemma 22 (p. 23) takes "a unitary `U` such that `U = [[B, 0, ·, ·], [0, B̃, ·, ·], …]`",
which "must exist because `‖B‖ ≤ 1` and `‖B̃‖ ≤ 1`". The print gives no construction, so it is proved
here (rule 4). For contractions `T₀`, `T₁` on `E`, the map `v ↦ (T₀v₀, T₁v₁, D₀v₀, D₁v₁)` with the
defects `D = √(I − T†T)` (Mathlib's `CFC.sqrt`) is an isometry on the vectors with `v₂ = v₃ = 0`;
Mathlib's `LinearIsometry.extend` extends it to an isometry of `F E`, which is unitary. Its block
`(0, 0)` is `T₀`, its block `(1, 1)` is `T₁`, and its blocks `(1, 0)`, `(0, 1)` are `0`.
-/

namespace QCertBench.SVROBUST

open scoped InnerProductSpace
open QCertBench.QSVT

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-! ### The defect of a contraction -/

/-- The defect `√(I − T†T)`. -/
def defect (T : E →L[ℂ] E) : E →L[ℂ] E := CFC.sqrt (1 - star T * T)

theorem one_sub_star_mul_nonneg {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 1) : 0 ≤ 1 - star T * T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨(IsSelfAdjoint.one _).sub (IsSelfAdjoint.star_mul_self T), fun x => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  have h : ⟪(1 - star T * T) x, x⟫_ℂ = ⟪x, x⟫_ℂ - ⟪T x, T x⟫_ℂ := by
    show ⟪x - star T (T x), x⟫_ℂ = _
    rw [inner_sub_left, inner_star_left]
  rw [h, map_sub, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
  have h1 : ‖T x‖ ≤ ‖x‖ := (T.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hT)
  nlinarith [norm_nonneg (T x)]

/-- `‖Tx‖² + ‖Dx‖² = ‖x‖²` for a contraction `T` and its defect `D`. -/
theorem norm_sq_add_norm_sq_defect {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 1) (x : E) :
    ‖T x‖ ^ 2 + ‖defect T x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hD : star (defect T) = defect T := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have hDD : defect T * defect T = 1 - star T * T :=
    CFC.sqrt_mul_sqrt_self _ (one_sub_star_mul_nonneg hT)
  have h : ⟪defect T x, defect T x⟫_ℂ = ⟪x, x⟫_ℂ - ⟪T x, T x⟫_ℂ := by
    rw [← inner_star_left, hD]
    show ⟪(defect T * defect T) x, x⟫_ℂ = _
    rw [hDD]
    show ⟪x - star T (T x), x⟫_ℂ = _
    rw [inner_sub_left, inner_star_left]
  have h' := congrArg RCLike.re h
  rw [map_sub, inner_self_eq_norm_sq, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h'
  linarith

/-! ### The first two blocks -/

/-- The vectors of `F E` with `v₂ = v₃ = 0`. -/
def low : Submodule ℂ (F E) where
  carrier := {v | v 2 = 0 ∧ v 3 = 0}
  add_mem' := by
    rintro v w ⟨hv2, hv3⟩ ⟨hw2, hw3⟩
    simp [hv2, hv3, hw2, hw3]
  zero_mem' := by simp
  smul_mem' := by
    rintro c v ⟨hv2, hv3⟩
    simp [hv2, hv3]

theorem mem_low {v : F E} : v ∈ low ↔ v 2 = 0 ∧ v 3 = 0 := Iff.rfl

variable (T₀ T₁ : E →L[ℂ] E)

/-- `v ↦ (T₀v₀, T₁v₁, D₀v₀, D₁v₁)`. -/
def colMap : F E →L[ℂ] F E :=
  blk ![(T₀ : E →ₗ[ℂ] E) ∘ₗ LinearMap.proj 0, (T₁ : E →ₗ[ℂ] E) ∘ₗ LinearMap.proj 1,
    (defect T₀ : E →ₗ[ℂ] E) ∘ₗ LinearMap.proj 0, (defect T₁ : E →ₗ[ℂ] E) ∘ₗ LinearMap.proj 1]

theorem colMap_apply_zero (v : F E) : colMap T₀ T₁ v 0 = T₀ (v 0) := rfl

theorem colMap_apply_one (v : F E) : colMap T₀ T₁ v 1 = T₁ (v 1) := rfl

theorem norm_colMap {T₀ T₁ : E →L[ℂ] E} (h₀ : ‖T₀‖ ≤ 1) (h₁ : ‖T₁‖ ≤ 1) {v : F E} (hv : v ∈ low) :
    ‖colMap T₀ T₁ v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Fin.sum_univ_four]
  have e : ∀ i : Fin 4, colMap T₀ T₁ v i =
      ![T₀ (v 0), T₁ (v 1), defect T₀ (v 0), defect T₁ (v 1)] i := by
    intro i; fin_cases i <;> rfl
  simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [(mem_low.mp hv).1, (mem_low.mp hv).2, norm_zero]
  have a := norm_sq_add_norm_sq_defect h₀ (v 0)
  have b := norm_sq_add_norm_sq_defect h₁ (v 1)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  linarith

/-- The isometry `v ↦ (T₀v₀, T₁v₁, D₀v₀, D₁v₁)` on `low`. -/
def colIso {T₀ T₁ : E →L[ℂ] E} (h₀ : ‖T₀‖ ≤ 1) (h₁ : ‖T₁‖ ≤ 1) : low (E := E) →ₗᵢ[ℂ] F E where
  toLinearMap := (colMap T₀ T₁ : F E →ₗ[ℂ] F E).domRestrict (low (E := E))
  norm_map' v := norm_colMap h₀ h₁ v.2

/-- The extension of `colIso` to an isometry of `F E`, as a linear isometric equivalence. -/
def dilEquiv {T₀ T₁ : E →L[ℂ] E} (h₀ : ‖T₀‖ ≤ 1) (h₁ : ‖T₁‖ ≤ 1) : F E ≃ₗᵢ[ℂ] F E :=
  (colIso h₀ h₁).extend.toLinearIsometryEquiv rfl

/-- **The unitary of GSLW's proof**: `[[T₀, 0, ·, ·], [0, T₁, ·, ·], …]`. -/
def dil {T₀ T₁ : E →L[ℂ] E} (h₀ : ‖T₀‖ ≤ 1) (h₁ : ‖T₁‖ ≤ 1) : F E →L[ℂ] F E :=
  ((Unitary.linearIsometryEquiv.symm (dilEquiv h₀ h₁) : unitary (F E →L[ℂ] F E)) :
    F E →L[ℂ] F E)

variable {T₀ T₁}

theorem dil_mem_unitary (h₀ : ‖T₀‖ ≤ 1) (h₁ : ‖T₁‖ ≤ 1) :
    dil h₀ h₁ ∈ unitary (F E →L[ℂ] F E) :=
  (Unitary.linearIsometryEquiv.symm (dilEquiv h₀ h₁)).2

/-- On `low`, `dil` is `v ↦ (T₀v₀, T₁v₁, D₀v₀, D₁v₁)`. -/
theorem dil_apply (h₀ : ‖T₀‖ ≤ 1) (h₁ : ‖T₁‖ ≤ 1) {v : F E} (hv : v ∈ low) :
    dil h₀ h₁ v = colMap T₀ T₁ v := by
  have h : dil h₀ h₁ v = (colIso h₀ h₁).extend v := by
    rw [dil, Unitary.coe_symm_linearIsometryEquiv_apply]
    rfl
  rw [h, show v = ((⟨v, hv⟩ : low) : F E) from rfl, LinearIsometry.extend_apply]
  rfl

end

end QCertBench.SVROBUST
