import QCertBench.EFFGAP.Statement
import QCertBench.JORDAN.Basic
import QCertBench.JORDANROT.Basic

/-!
# EFFGAP: the eigenvectors of a product of two reflections

The block's use of `spectral`: the product `R_B R_A` preserves inner products, so a complete
orthonormal set of eigenvectors exists, with phases in `(−π, π]` (`exists_phaseEigenbasis`), as
`LMRSS11` Lemma 4.2 presupposes. Mathlib's spectral theorem is stated for symmetric operators; the
proof here follows the pattern of its `orthogonalComplement_iSup_eigenspaces_eq_bot`.

* `refl_inner`, `reflProd_inner`, `refl_norm`: the reflections preserve inner products and norms.
* `eigen_norm`, `eigen_eq_of_inner_ne_zero`: eigenvalues have norm one; eigenvectors for different
  eigenvalues are orthogonal.
* `abs_le_of_exp_eq`: a phase in `(−π, π]` has the smallest absolute value among the phases of its
  eigenvalue, so `Bel13`'s real `θ` and `LMRSS11`'s principal `θ(β)` keep the same eigenvectors.
* `smallPhaseProj_eq_lmrProj`: the two forms of `P_Θ` agree, for every such set.
* `mon18Proj_eq`: `Mon18`'s `P_χ` is `P_{2χ}`.
-/

namespace QCertBench.EFFGAP

open scoped InnerProductSpace
open QCertBench.JORDANROT QCertBench.JORDAN Module.End

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

section General

/-- `Mon18`'s span is `Bel13`'s at `2χ`. -/
theorem mon18Space_eq (U : E →L[ℂ] E) (χ : ℝ) : mon18Space U χ = smallPhaseSpace U (2 * χ) := by
  rw [mon18Space, smallPhaseSpace]
  congr 1
  ext v
  constructor
  · rintro ⟨θ, hθ, hv⟩
    refine ⟨2 * θ, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · rw [hv]
      push_cast
      rfl
  · rintro ⟨θ, hθ, hv⟩
    refine ⟨θ / 2, ?_, ?_⟩
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · rw [hv]
      congr 2
      push_cast
      ring

/-- An isometry's eigenvalue has norm one. -/
theorem eigen_norm {U : E →L[ℂ] E} (hU : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ) {x : E} {μ : ℂ}
    (hx : x ≠ 0) (hμ : U x = μ • x) : ‖μ‖ = 1 := by
  have h := hU x x
  rw [hμ, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul'] at h
  have hne : ⟪x, x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hx
  have h1 : ((‖μ‖ : ℂ)) ^ 2 = 1 := mul_right_cancel₀ hne (by rw [h, one_mul])
  have h2 : ‖μ‖ ^ 2 = 1 := by exact_mod_cast h1
  nlinarith [norm_nonneg μ]

/-- Eigenvectors of an isometry that are not orthogonal have the same eigenvalue. -/
theorem eigen_eq_of_inner_ne_zero {U : E →L[ℂ] E} (hU : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ) {x y : E}
    {μ ν : ℂ} (hμ : U x = μ • x) (hν : U y = ν • y) (hxy : ⟪x, y⟫_ℂ ≠ 0) : μ = ν := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hxy
  have hnorm := eigen_norm hU hx hμ
  have h := hU x y
  rw [hμ, hν, inner_smul_left, inner_smul_right, ← mul_assoc] at h
  have h1 : (starRingEnd ℂ) μ * ν = 1 := mul_right_cancel₀ hxy (by rw [h, one_mul])
  have h2 : μ * (starRingEnd ℂ) μ = 1 := by
    rw [Complex.mul_conj', hnorm]
    simp
  calc μ = μ * ((starRingEnd ℂ) μ * ν) := by rw [h1, mul_one]
    _ = (μ * (starRingEnd ℂ) μ) * ν := by ring
    _ = ν := by rw [h2, one_mul]

/-- A phase in `(−π, π]` has the smallest absolute value among the phases of its eigenvalue. -/
theorem abs_le_of_exp_eq {θ θ' : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi)
    (h : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((θ' : ℂ) * Complex.I)) :
    |θ| ≤ |θ'| := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hre : θ = θ' + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have hpi := Real.pi_pos
  have habs : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have h2 : θ' ≥ Real.pi := by nlinarith [hθ.1]
    exact habs.trans (h2.trans (le_abs_self θ'))
  · simp at hre
    rw [hre]
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    have h2 : θ' ≤ -Real.pi := by nlinarith [hθ.2]
    exact habs.trans ((le_neg.mp h2).trans (neg_le_abs θ'))

variable [FiniteDimensional ℂ E]

/-- `Mon18`'s `P_χ` is `P_{2χ}`. -/
theorem mon18Proj_eq (U : E →L[ℂ] E) (χ : ℝ) (x : E) :
    mon18Proj U χ x = smallPhaseProj U (2 * χ) x := by
  have key : ∀ K L : Submodule ℂ E, K = L → K.starProjection = L.starProjection := by
    rintro K _ rfl
    rfl
  rw [mon18Proj, smallPhaseProj, key _ _ (mon18Space_eq U χ)]

omit [FiniteDimensional ℂ E] in
/-- The eigenspaces of an isometry are mutually orthogonal. -/
theorem orthogonalFamily_eigenspaces (U : E →L[ℂ] E) (hU : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ) :
    OrthogonalFamily ℂ (fun μ : Eigenvalues (U : E →ₗ[ℂ] E) => eigenspace (U : E →ₗ[ℂ] E) μ)
      fun μ => (eigenspace (U : E →ₗ[ℂ] E) μ).subtypeₗᵢ := by
  rintro μ ν hμν ⟨v, hv⟩ ⟨w, hw⟩
  change ⟪v, w⟫_ℂ = 0
  by_contra hne
  exact hμν (Subtype.ext (eigen_eq_of_inner_ne_zero hU (mem_eigenspace_iff.mp hv)
    (mem_eigenspace_iff.mp hw) hne))

/-- **The eigenspaces of an isometry span the space**: otherwise their orthogonal complement,
which the isometry preserves, would hold another eigenvector. -/
theorem orthogonal_iSup_eigenspaces (U : E →L[ℂ] E) (hU : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ) :
    (⨆ μ : Eigenvalues (U : E →ₗ[ℂ] E), eigenspace (U : E →ₗ[ℂ] E) μ)ᗮ = ⊥ := by
  by_contra hne
  set M : Submodule ℂ E := (⨆ μ : Eigenvalues (U : E →ₗ[ℂ] E), eigenspace (U : E →ₗ[ℂ] E) μ)ᗮ
    with hM
  have hinv : ∀ x ∈ M, (U : E →ₗ[ℂ] E) x ∈ M := by
    intro x hx
    rw [hM, ← Submodule.iInf_orthogonal, Submodule.mem_iInf] at hx ⊢
    intro μ
    have hxμ := hx μ
    rw [Submodule.mem_orthogonal] at hxμ ⊢
    intro u hu
    by_cases hu0 : u = 0
    · simp [hu0]
    have hUu : U u = (μ : ℂ) • u := mem_eigenspace_iff.mp hu
    have hnorm := eigen_norm hU hu0 hUu
    have hμ0 : (μ : ℂ) ≠ 0 := by
      intro h
      rw [h] at hnorm
      simp at hnorm
    have hu' : u = U ((μ : ℂ)⁻¹ • u) := by
      rw [map_smul, hUu, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
    change ⟪u, U x⟫_ℂ = 0
    rw [hu', hU, inner_smul_left, hxμ u hu, mul_zero]
  obtain ⟨v, hvM, hv1, μ, hμ⟩ := exists_unit_eigenvector (U : E →ₗ[ℂ] E) M hne hinv
  have hv0 : v ≠ 0 := by
    intro h
    rw [h] at hv1
    simp at hv1
  have hmem : v ∈ eigenspace (U : E →ₗ[ℂ] E) μ := mem_eigenspace_iff.mpr hμ
  have hev : HasEigenvalue (U : E →ₗ[ℂ] E) μ := hasEigenvalue_of_hasEigenvector ⟨hmem, hv0⟩
  have hsup : v ∈ ⨆ μ : Eigenvalues (U : E →ₗ[ℂ] E), eigenspace (U : E →ₗ[ℂ] E) μ :=
    Submodule.mem_iSup_of_mem (⟨μ, hev⟩ : Eigenvalues (U : E →ₗ[ℂ] E)) hmem
  have hzero : ⟪v, v⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hvM v hsup
  exact hv0 (inner_self_eq_zero.mp hzero)

/-- **A complete orthonormal set of eigenvectors, with phases in `(−π, π]`**, for an isometry on a
finite-dimensional space: the set `LMRSS11` Lemma 4.2 starts from. -/
theorem exists_phaseEigenbasis (U : E →L[ℂ] E) (hU : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E)
      (θ : Fin (Module.finrank ℂ E) → ℝ), IsPhaseEigenbasis U b θ := by
  classical
  have hOF := orthogonalFamily_eigenspaces U hU
  have hI : DirectSum.IsInternal
      (fun μ : Eigenvalues (U : E →ₗ[ℂ] E) => eigenspace (U : E →ₗ[ℂ] E) μ) :=
    hOF.isInternal_iff.mpr (orthogonal_iSup_eigenspaces U hU)
  let b := hI.subordinateOrthonormalBasis rfl hOF
  let idx := fun a => hI.subordinateOrthonormalBasisIndex rfl a hOF
  refine ⟨b, fun a => Complex.arg (idx a : ℂ), fun a => ⟨⟨Complex.neg_pi_lt_arg _,
    Complex.arg_le_pi _⟩, ?_⟩⟩
  have hmem : b a ∈ eigenspace (U : E →ₗ[ℂ] E) (idx a) :=
    hI.subordinateOrthonormalBasis_subordinate rfl a hOF
  have hUb : U (b a) = (idx a : ℂ) • b a := mem_eigenspace_iff.mp hmem
  have hnorm : ‖(idx a : ℂ)‖ = 1 := eigen_norm hU (b.orthonormal.ne_zero a) hUb
  have hexp : Complex.exp ((Complex.arg (idx a : ℂ) : ℂ) * Complex.I) = (idx a : ℂ) := by
    have := Complex.norm_mul_exp_arg_mul_I (idx a : ℂ)
    rwa [hnorm, Complex.ofReal_one, one_mul] at this
  rw [hexp]
  exact hUb

/-- **The two forms of `P_Θ` agree**, for every complete orthonormal set of eigenvectors with
phases in `(−π, π]`. -/
theorem smallPhaseProj_eq_lmrProj {U : E →L[ℂ] E} (hU : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ) {n : ℕ}
    {b : OrthonormalBasis (Fin n) ℂ E} {θ : Fin n → ℝ} (hb : IsPhaseEigenbasis U b θ) (Θ : ℝ)
    (x : E) : smallPhaseProj U Θ x = lmrProj b θ Θ x := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨θ i, (Finset.mem_filter.mp hi).2, (hb i).2⟩
  · intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨θ', hθ', hUw⟩ := hw
      rw [← b.sum_inner_mul_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : |θ i| ≤ Θ
      · have : ⟪b i, x - lmrProj b θ Θ x⟫_ℂ = 0 := by
          rw [inner_sub_right, lmrProj, b.orthonormal.inner_right_sum _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩), sub_self]
        rw [← inner_conj_symm, this]
        simp
      · have : ⟪b i, w⟫_ℂ = 0 := by
          by_contra hne
          have heq := eigen_eq_of_inner_ne_zero hU (hb i).2 hUw hne
          exact hi ((abs_le_of_exp_eq (hb i).1 heq).trans hθ')
        rw [this, mul_zero]
    | zero => simp
    | add a c _ _ ha hc => rw [inner_add_right, ha, hc, add_zero]
    | smul z a _ ha => rw [inner_smul_right, ha, mul_zero]

end General

section Reflections

variable [FiniteDimensional ℂ E]

/-- A reflection preserves inner products. -/
theorem refl_inner {P : E →L[ℂ] E} (hP : IsStarProjection P) (x y : E) :
    ⟪refl P x, refl P y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have h1 : ⟪P x, P y⟫_ℂ = ⟪x, P y⟫_ℂ := by rw [proj_inner hP, proj_idem hP]
  have h2 : ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := proj_inner hP x y
  have h2c : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  rw [refl_apply, refl_apply, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
    inner_smul_left, inner_smul_right, inner_smul_right, h1, h2, h2c]
  ring

/-- A product of two reflections preserves inner products. -/
theorem reflProd_inner {A B : E →L[ℂ] E} (hA : IsStarProjection A) (hB : IsStarProjection B)
    (x y : E) : ⟪reflProd B A x, reflProd B A y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [reflProd_apply, reflProd_apply, refl_inner hB, refl_inner hA]

/-- A reflection preserves norms. -/
theorem refl_norm {P : E →L[ℂ] E} (hP : IsStarProjection P) (x : E) : ‖refl P x‖ = ‖x‖ := by
  have h := refl_inner hP x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖refl P x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

end Reflections

end

end QCertBench.EFFGAP
