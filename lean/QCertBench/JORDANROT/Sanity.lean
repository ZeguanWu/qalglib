import QCertBench.JORDANROT.Main
import QCertBench.JORDANROT.Blocks
import QCertBench.JORDAN.Sanity
import QCertBench.ROT2.Sanity

/-!
# JORDANROT: sanity checks for the statement

Everything here is proved; nothing here is part of the statement.

1. **The reflections are the sources' reflections, and the sign does not matter for the product.**
   `refl K.starProjection` is Mathlib's `K.reflection` (`2P − I`). ROT2's `reflSub K = I − 2P_K` is
   `−refl K.starProjection`, and also `refl Kᗮ.starProjection` (`reflSub_eq_neg`, `reflSub_eq_refl`).
   With the other sign, `(I − 2P)(I − 2Q) = R_P R_Q` (`neg_mul_neg_refl`).
2. **GSLW's footnote 8.** A reflection there is a Hermitian operator whose eigenvalues are `±1`. Such
   an operator is `refl P` for the projector `P = (T + I)/2`
   (`exists_refl_of_selfAdjoint`), and each `refl P` is self-adjoint and squares to the identity
   (`refl_isSelfAdjoint`, `refl_mul_self`). Szegedy's `ref_A` fixes `A` and negates `Aᗮ`
   (`refl_starProjection_of_mem`, `refl_starProjection_of_mem_orthogonal`).
3. **Both signs occur on one-dimensional blocks, and clause 1 is not trivial.** `reflProd 0 0 = 1`,
   `reflProd 1 0 = −1`, and `reflProd 0 1 = −1`.
4. **Direct check of the spectrum, without the main proof.** In `ℂ²` with JORDAN's example
   `P = |e₀⟩⟨e₀|`, `Q = |h⟩⟨h|`, at angle `π/4`, a direct computation gives
   `R_P R_Q u = (u₁, −u₀)` (`example_reflProd_apply`), and its eigenvalues are exactly `±i`
   (`example_hasEigenvalue_iff`), which are `e^{±2i·π/4}` (`example_exp`, `example_exp_neg`). So `1`
   and `−1` are not eigenvalues when there is no one-dimensional block, and the angle is `2θ`, not
   `θ` (which would give `e^{±iπ/4}`).
5. **Every angle occurs.** For each `θ ∈ (0, π/2)` there is a plane on which the two-dimensional
   clause applies (`example_angle`), so clauses 2 and 3 are not vacuous over the block's range; the
   eigenvalues then are `e^{±2iθ}` by the main theorem (`example_angle_eigenvalue`).
-/

namespace QCertBench.JORDANROT

open scoped InnerProductSpace
open QCertBench.JORDAN

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `refl K.starProjection` is Mathlib's `K.reflection`. -/
theorem refl_starProjection_eq_reflection (K : Submodule ℂ E) [K.HasOrthogonalProjection] (x : E) :
    refl K.starProjection x = K.reflection x := by
  rw [refl_apply, Submodule.reflection_apply]
  simp [two_smul]

/-- ROT2's `reflSub K = I − 2P_K` is `−R_{P_K}`. -/
theorem reflSub_eq_neg (K : Submodule ℂ E) [K.HasOrthogonalProjection] :
    ROT2.reflSub K = -refl K.starProjection := by
  ext x
  change ROT2.reflSub K x = -(refl K.starProjection x)
  rw [ROT2.reflSub_apply, refl_apply]
  abel

/-- ROT2's `reflSub K = I − 2P_K` is `R_{P_{Kᗮ}}`. -/
theorem reflSub_eq_refl (K : Submodule ℂ E) [K.HasOrthogonalProjection] :
    ROT2.reflSub K = refl Kᗮ.starProjection := by
  ext x
  rw [ROT2.reflSub_apply, refl_apply, Submodule.starProjection_orthogonal_val]
  module

/-- The other sign convention gives the same product: `(I − 2P)(I − 2Q) = R_P R_Q`. -/
theorem neg_mul_neg_refl (P Q : E →L[ℂ] E) :
    ((1 : E →L[ℂ] E) - (2 : ℂ) • P) * (1 - (2 : ℂ) • Q) = reflProd P Q := by
  rw [reflProd, refl, refl, ← neg_sub, ← neg_sub ((2 : ℂ) • Q), neg_mul_neg]

theorem reflProd_zero_zero : reflProd (0 : E →L[ℂ] E) 0 = 1 := by
  simp [reflProd, refl]

theorem reflProd_one_zero : reflProd (1 : E →L[ℂ] E) 0 = -1 := by
  ext x
  simp [reflProd, refl, two_smul]

theorem reflProd_zero_one : reflProd (0 : E →L[ℂ] E) 1 = -1 := by
  ext x
  simp [reflProd, refl, two_smul]

theorem refl_starProjection_of_mem {K : Submodule ℂ E} [K.HasOrthogonalProjection] {x : E}
    (hx : x ∈ K) : refl K.starProjection x = x := by
  rw [refl_apply, Submodule.starProjection_eq_self_iff.mpr hx, two_smul, add_sub_cancel_right]

theorem refl_starProjection_of_mem_orthogonal {K : Submodule ℂ E} [K.HasOrthogonalProjection]
    {x : E} (hx : x ∈ Kᗮ) : refl K.starProjection x = -x := by
  rw [refl_apply, (Submodule.starProjection_apply_eq_zero_iff K).mpr hx, smul_zero, zero_sub]

variable [CompleteSpace E]

theorem refl_isSelfAdjoint {P : E →L[ℂ] E} (hP : IsStarProjection P) : IsSelfAdjoint (refl P) := by
  rw [IsSelfAdjoint, refl, star_sub, star_smul, star_one, hP.isSelfAdjoint.star_eq]
  simp

theorem refl_mul_self {P : E →L[ℂ] E} (hP : IsStarProjection P) : refl P * refl P = 1 := by
  ext x
  have hidem : P (P x) = P x := proj_idem hP x
  change refl P (refl P x) = x
  rw [refl_apply, refl_apply, map_sub, map_smul, hidem]
  module

/-- **GSLW's footnote 8**: a Hermitian operator with square `I` (its eigenvalues are `±1`) is
`R_P` for the orthogonal projector `P = (T + I)/2`. -/
theorem exists_refl_of_selfAdjoint {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) (hT2 : T * T = 1) :
    ∃ P : E →L[ℂ] E, IsStarProjection P ∧ refl P = T := by
  refine ⟨(2 : ℂ)⁻¹ • (T + 1), ⟨?_, ?_⟩, ?_⟩
  · rw [IsIdempotentElem, smul_mul_smul_comm, add_mul, mul_add, mul_add, hT2, mul_one, one_mul,
      mul_one]
    ext x
    simp only [_root_.smul_apply, _root_.add_apply, one_apply_eq_self]
    have h4 : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
    rw [h4]
    module
  · rw [IsSelfAdjoint, star_smul, star_add, star_one, hT.star_eq]
    simp
  · rw [refl, smul_smul, show (2 : ℂ) * (2 : ℂ)⁻¹ = 1 by norm_num, one_smul, add_sub_cancel_right]

end General

section Example

/-- The plane `ℂ²`. -/
local notation "C2" => EuclideanSpace ℂ (Fin 2)

theorem Qh_apply (u : C2) (j : Fin 2) : (Qh u) j = (u 0 + u 1) / 2 := by
  have h : (Qh u) j = ((Real.sqrt 2)⁻¹ : ℂ) * (u 0 + u 1) * ((Real.sqrt 2)⁻¹ : ℂ) := by
    simp [Qh, inner_hvec, hvec_apply]
  rw [h, mul_comm, ← mul_assoc, sqrt2_inv_sq]
  ring

theorem P0_apply (u : C2) (j : Fin 2) : (P0 u) j = u 0 * e0 j := by
  simp [P0, inner_e0]

theorem refl_C2_apply (T : C2 →L[ℂ] C2) (u : C2) (j : Fin 2) :
    (refl T u) j = 2 * (T u) j - u j := by
  rw [refl_apply]
  simp

/-- **`R_P R_Q` on `ℂ²`, computed directly**: `(u₀, u₁) ↦ (u₁, −u₀)`. -/
theorem example_reflProd_apply (u : C2) :
    (reflProd P0 Qh u) 0 = u 1 ∧ (reflProd P0 Qh u) 1 = -u 0 := by
  have hQ0 : (refl Qh u) 0 = u 1 := by
    rw [refl_C2_apply, Qh_apply]
    ring
  have hQ1 : (refl Qh u) 1 = u 0 := by
    rw [refl_C2_apply, Qh_apply]
    ring
  constructor
  · rw [reflProd_apply, refl_C2_apply, P0_apply, e0_apply, hQ0]
    simp
    ring
  · rw [reflProd_apply, refl_C2_apply, P0_apply, e0_apply, hQ1]
    simp

/-- **The eigenvalues of `R_P R_Q` on `ℂ²`, computed directly, are exactly `±i`.** -/
theorem example_hasEigenvalue_iff (μ : ℂ) :
    Module.End.HasEigenvalue (reflProd P0 Qh : C2 →ₗ[ℂ] C2) μ ↔
      μ = Complex.I ∨ μ = -Complex.I := by
  constructor
  · intro hμ
    obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
    have h1 : reflProd P0 Qh u = μ • u := Module.End.mem_eigenspace_iff.mp hu.1
    obtain ⟨h0', h1'⟩ := example_reflProd_apply u
    rw [h1] at h0' h1'
    have e0' : μ * u 0 = u 1 := by simpa using h0'
    have e1' : μ * u 1 = -u 0 := by simpa using h1'
    have hu0 : u 0 ≠ 0 := by
      intro h
      apply hu.2
      refine C2_ext_zero h ?_
      rw [← e0', h, mul_zero]
    have hsq : (μ - Complex.I) * (μ + Complex.I) = 0 := by
      apply mul_left_cancel₀ hu0
      linear_combination μ * e0' + e1' - u 0 * Complex.I_mul_I
    rcases mul_eq_zero.mp hsq with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · have key : ∀ z : ℂ, z * z = -1 → Module.End.HasEigenvalue (reflProd P0 Qh : C2 →ₗ[ℂ] C2) z := by
      intro z hz
      have hne : e0 + z • e1 ≠ 0 := add_smul_ne_zero norm_e0 (by simp [inner_e0, e1_apply]) z
      refine hasEigenvalue_of_apply hne ?_
      obtain ⟨h0', h1'⟩ := example_reflProd_apply (e0 + z • e1)
      ext j
      fin_cases j
      · simp only [Fin.zero_eta] at h0' ⊢
        rw [h0']
        simp [e0_apply, e1_apply]
      · simp only [Fin.mk_one] at h1' ⊢
        rw [h1']
        simp [e0_apply, e1_apply, hz]
    rintro (rfl | rfl)
    · exact key _ Complex.I_mul_I
    · exact key _ (by rw [neg_mul_neg, Complex.I_mul_I])

/-- `e^{2i·π/4} = i`: the eigenvalue the statement gives at `θ = π/4`. -/
theorem example_exp :
    Complex.exp (((2 * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [exp_two_mul, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- `e^{−2i·π/4} = −i`. -/
theorem example_exp_neg :
    Complex.exp (-(((2 * (Real.pi / 4) : ℝ) : ℂ) * Complex.I)) = -Complex.I := by
  rw [exp_neg_two_mul, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- The line at angle `θ` from `e₀`. -/
def vθ (θ : ℝ) : C2 := (Real.cos θ : ℂ) • e0 + (Real.sin θ : ℂ) • e1

theorem inner_e0_vθ (θ : ℝ) : ⟪e0, vθ θ⟫_ℂ = (Real.cos θ : ℂ) := by
  rw [vθ, inner_add_right, inner_smul_right, inner_smul_right, inner_e0, inner_e0, e0_apply,
    e1_apply]
  simp

theorem norm_vθ (θ : ℝ) : ‖vθ θ‖ = 1 := by
  have h01 : ⟪e0, e1⟫_ℂ = 0 := by simp [inner_e0, e1_apply]
  have h10 : ⟪e1, e0⟫_ℂ = 0 := by simp [inner_e1, e0_apply]
  have h : ⟪vθ θ, vθ θ⟫_ℂ = 1 := by
    have := ROT2.inner_comb (𝕜 := ℂ) h01 norm_e0 norm_e1 (Real.cos θ) (Real.sin θ)
      (Real.cos θ) (Real.sin θ)
    have hone : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
      nlinarith [Real.cos_sq_add_sin_sq θ]
    rw [hone] at this
    simpa [vθ] using this
  have h4 : ‖vθ θ‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h]
    simp
  nlinarith [norm_nonneg (vθ θ)]

/-- `P = |v_θ⟩⟨v_θ|`. -/
def Pθ (θ : ℝ) : C2 →L[ℂ] C2 := InnerProductSpace.rankOne ℂ (vθ θ) (vθ θ)

/-- `Q = |e₀⟩⟨e₀|`. -/
def Qe : C2 →L[ℂ] C2 := InnerProductSpace.rankOne ℂ e0 e0

theorem Pθ_isStarProjection (θ : ℝ) : IsStarProjection (Pθ θ) :=
  InnerProductSpace.isStarProjection_rankOne_self (norm_vθ θ)

theorem Qe_isStarProjection : IsStarProjection Qe :=
  InnerProductSpace.isStarProjection_rankOne_self norm_e0

/-- **Every angle occurs**: for each `θ` the plane is an angle block of `P = |v_θ⟩⟨v_θ|` and
`Q = |e₀⟩⟨e₀|` at angle `θ`, and for `θ ∈ (0, π/2)` it is a Jordan decomposition with one block. -/
theorem example_angle {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    IsJordanDecomposition (Pθ θ) Qe (fun _ : Fin 1 => (⊤ : Submodule ℂ C2)) := by
  refine ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, iSup_const, fun _ => ?_⟩
  refine ⟨fun x _ => Submodule.mem_top, fun x _ => Submodule.mem_top,
    Or.inr ⟨finrank_top_C2, θ, hθ, vθ θ, e0, Submodule.mem_top, Submodule.mem_top, norm_vθ θ,
      norm_e0, ?_, fun x _ => ⟨rfl, rfl⟩⟩⟩
  rw [← inner_conj_symm, inner_e0_vθ, Complex.conj_ofReal]

/-- At each `θ ∈ (0, π/2)` the main theorem gives the eigenvalue `e^{2iθ}` of that pair. -/
theorem example_angle_eigenvalue {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    Module.End.HasEigenvalue (reflProd (Pθ θ) Qe : C2 →ₗ[ℂ] C2)
      (Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) := by
  refine ((statement C2 (Pθ θ) Qe (Pθ_isStarProjection θ) Qe_isStarProjection).2 _ _
    (example_angle hθ)).2.2 _ |>.mpr ⟨0, Or.inr ⟨finrank_top_C2, θ, hθ, ?_, Or.inl rfl⟩⟩
  refine ⟨vθ θ, e0, Submodule.mem_top, Submodule.mem_top, norm_vθ θ, norm_e0, ?_,
    fun x _ => ⟨rfl, rfl⟩⟩
  rw [← inner_conj_symm, inner_e0_vθ, Complex.conj_ofReal]

end Example

end

end QCertBench.JORDANROT
