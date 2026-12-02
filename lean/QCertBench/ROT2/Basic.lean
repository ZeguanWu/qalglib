import QCertBench.ROT2.Statement

/-!
# ROT2: basic facts about the definitions

The definitions of `Statement.lean` written out as formulas, the action of `R_K` on good and bad
vectors, and the splitting `|Ψ⟩ = |Ψ₁⟩ + |Ψ₀⟩` with `‖Ψ‖² = a + ‖Ψ₀‖²`.
-/

namespace QCertBench.ROT2

open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

theorem reflSub_apply (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (x : E) :
    reflSub K x = x - (2 : 𝕜) • K.starProjection x := by
  simp [reflSub]

theorem reflState_apply (ψ x : E) :
    reflState (𝕜 := 𝕜) ψ x = x - (2 : 𝕜) • (⟪ψ, x⟫_𝕜 • ψ) := by
  simp [reflState]

theorem iter_apply (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (ψ x : E) :
    iter K ψ x = -reflState (𝕜 := 𝕜) ψ (reflSub K x) := by
  simp [iter]

/-- `Q x = −R_K x + 2⟨ψ|R_K x⟩ψ`. -/
theorem iter_apply' (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (ψ x : E) :
    iter K ψ x = -reflSub K x + (2 : 𝕜) • (⟪ψ, reflSub K x⟫_𝕜 • ψ) := by
  rw [iter_apply, reflState_apply]
  abel

/-- `R_K` negates good vectors. -/
theorem reflSub_of_mem {K : Submodule 𝕜 E} [K.HasOrthogonalProjection] {g : E} (hg : g ∈ K) :
    reflSub K g = -g := by
  rw [reflSub_apply, Submodule.starProjection_eq_self_iff.mpr hg, two_smul]
  abel

/-- `R_K` fixes bad vectors. -/
theorem reflSub_of_mem_orthogonal {K : Submodule 𝕜 E} [K.HasOrthogonalProjection] {b : E}
    (hb : b ∈ Kᗮ) : reflSub K b = b := by
  rw [reflSub_apply, (Submodule.starProjection_apply_eq_zero_iff K).mpr hb, smul_zero, sub_zero]

theorem good_mem (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (ψ : E) : good K ψ ∈ K :=
  K.starProjection_apply_mem ψ

theorem bad_mem (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (ψ : E) : bad K ψ ∈ Kᗮ :=
  Kᗮ.starProjection_apply_mem ψ

theorem good_add_bad (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (ψ : E) :
    good K ψ + bad K ψ = ψ := by
  simp [good, bad, Submodule.starProjection_orthogonal]

theorem inner_good_bad (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (ψ : E) :
    ⟪good K ψ, bad K ψ⟫_𝕜 = 0 :=
  (Submodule.mem_orthogonal K _).mp (bad_mem K ψ) _ (good_mem K ψ)

theorem inner_bad_good (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (ψ : E) :
    ⟪bad K ψ, good K ψ⟫_𝕜 = 0 :=
  (Submodule.mem_orthogonal' K _).mp (bad_mem K ψ) _ (good_mem K ψ)

/-- `‖Ψ‖² = a + ‖Ψ₀‖²`. -/
theorem norm_sq_eq (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (ψ : E) :
    ‖ψ‖ ^ 2 = succProb K ψ + ‖bad K ψ‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (inner_good_bad K ψ)
  rw [good_add_bad] at h
  rw [succProb, sq, sq, sq, h]

end QCertBench.ROT2
