import QCertBench.JORDAN.Statement

/-!
# JORDAN: facts about orthogonal projectors and invariant subspaces

For a star projection `P` (`P ∘ P = P`, `P† = P`): `P` fixes its range, is symmetric for the
inner product, `⟨x|Px⟩ = ‖Px‖²`, and `‖x‖² = ‖Px‖² + ‖x − Px‖²`. Invariant subspaces of
self-adjoint maps have invariant orthogonal complements. A line spanned by a common eigenvector is
a one-dimensional block, and every endomorphism of a nonzero subspace has a unit eigenvector
(block `spectral`, through Mathlib's `Module.End.exists_eigenvalue`).
-/

namespace QCertBench.JORDAN

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem inner_self_of_norm_one {v : E} (hv : ‖v‖ = 1) : ⟪v, v⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hv]
  simp

section Projector

variable [CompleteSpace E] {P : E →L[ℂ] E}

theorem proj_idem (hP : IsStarProjection P) (x : E) : P (P x) = P x :=
  congrArg (fun T : E →L[ℂ] E => T x) hP.isIdempotentElem

theorem proj_inner (hP : IsStarProjection P) (x y : E) : ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ :=
  hP.isSelfAdjoint.isSymmetric x y

/-- `⟨x|Px⟩ = ‖Px‖²`. -/
theorem proj_inner_self (hP : IsStarProjection P) (x : E) :
    ⟪x, P x⟫_ℂ = ((‖P x‖ ^ 2 : ℝ) : ℂ) := by
  calc ⟪x, P x⟫_ℂ = ⟪x, P (P x)⟫_ℂ := by rw [proj_idem hP]
    _ = ⟪P x, P x⟫_ℂ := (proj_inner hP x (P x)).symm
    _ = ((‖P x‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-- `Px ⊥ x − Px`. -/
theorem proj_inner_sub (hP : IsStarProjection P) (x : E) : ⟪P x, x - P x⟫_ℂ = 0 := by
  rw [proj_inner hP, map_sub, proj_idem hP, sub_self, inner_zero_right]

/-- `‖x‖² = ‖Px‖² + ‖x − Px‖²`. -/
theorem proj_pythag (hP : IsStarProjection P) (x : E) :
    ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (proj_inner_sub hP x)
  rw [add_sub_cancel] at h
  rw [sq, sq, sq, h]

/-- A vector in the range of `P` is fixed by `P`. -/
theorem proj_of_mem_range (hP : IsStarProjection P) {x : E}
    (hx : x ∈ LinearMap.range (P : E →ₗ[ℂ] E)) :
    P x = x := by
  obtain ⟨y, rfl⟩ := hx
  exact proj_idem hP y

/-- The orthogonal complement of a subspace invariant under a star projection is invariant. -/
theorem invariant_orthogonal (hP : IsStarProjection P) {V : Submodule ℂ E}
    (hV : Invariant P V) : Invariant P Vᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  rw [← proj_inner hP]
  exact hx _ (hV u hu)

end Projector

theorem invariant_inf {T : E →L[ℂ] E} {V W : Submodule ℂ E} (hV : Invariant T V)
    (hW : Invariant T W) : Invariant T (V ⊓ W) :=
  fun x hx => ⟨hV x hx.1, hW x hx.2⟩

theorem invariant_top (T : E →L[ℂ] E) : Invariant T ⊤ :=
  fun _ _ => Submodule.mem_top

/-- A line spanned by a common eigenvector of `P` and `Q` is a one-dimensional block. -/
theorem isBlock_line {P Q : E →L[ℂ] E} {v : E} (hv : v ≠ 0) (hPv : P v ∈ ℂ ∙ v)
    (hQv : Q v ∈ ℂ ∙ v) : IsBlock P Q (ℂ ∙ v) := by
  have inv : ∀ T : E →L[ℂ] E, T v ∈ ℂ ∙ v → Invariant T (ℂ ∙ v) := by
    intro T hT x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hT
  exact ⟨inv P hPv, inv Q hQv, Or.inl (finrank_span_singleton hv)⟩

/-- Every endomorphism of `E` that maps a nonzero subspace `U` into itself has a unit eigenvector
in `U` (block `spectral`: Mathlib's `Module.End.exists_eigenvalue` over `ℂ`). -/
theorem exists_unit_eigenvector [FiniteDimensional ℂ E] (f : E →ₗ[ℂ] E) (U : Submodule ℂ E)
    (hU : U ≠ ⊥) (hf : ∀ x ∈ U, f x ∈ U) :
    ∃ v ∈ U, ‖v‖ = 1 ∧ ∃ μ : ℂ, f v = μ • v := by
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (f.restrict hf)
  obtain ⟨⟨v, hvU⟩, hv⟩ := hμ.exists_hasEigenvector
  have hfv : f v = μ • v := by
    have h := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv.1)
    simpa [LinearMap.restrict_apply] using h
  have hv0 : v ≠ 0 := fun h => hv.2 (Subtype.ext h)
  refine ⟨(‖v‖⁻¹ : ℂ) • v, U.smul_mem _ hvU, norm_smul_inv_norm hv0, μ, ?_⟩
  rw [map_smul, hfv, smul_comm]

end QCertBench.JORDAN
