import QCertBench.JORDANROT.Basic

/-!
# JORDANROT: the eigenvalues of `R_P R_Q`

The local derivation behind the block's "so": each block contributes its eigenvalues, and every
eigenvalue comes from a block (Szegedy, arXiv:quant-ph/0401053v1, Theorem 1 with §12 proves the same
list in the language of his discriminant matrix).
* `exp_two_mul`, `exp_neg_two_mul`: `e^{±2iθ} = cos 2θ ± i sin 2θ`.
* `rotation_eigenvector`, `rotation_eigenvector'`: `e₀ ∓ i e₁` is an eigenvector of the rotation
  matrix with eigenvalue `c ± i s`.
* `rotation_eigenvalue`: an eigenvalue of the rotation matrix is `c + i s` or `c − i s`.
* `exists_block_eigenvector`: an eigenvector of `R_P R_Q` projects to a nonzero eigenvector with the
  same eigenvalue in some block, because the block and its complement are both invariant.
* `hasEigenvalue_iff`: clause 3 of the statement.
-/

namespace QCertBench.JORDANROT

open scoped InnerProductSpace
open QCertBench.JORDAN

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem exp_two_mul (θ : ℝ) : Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) =
    (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

theorem exp_neg_two_mul (θ : ℝ) : Complex.exp (-(((2 * θ : ℝ) : ℂ) * Complex.I)) =
    (Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I := by
  rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
    Complex.ofReal_sin]
  ring

section Rotation

variable {T : E →L[ℂ] E} {e₀ e₁ : E} {c s : ℂ}

/-- `e₀ − i e₁` is an eigenvector of the rotation matrix with eigenvalue `c + i s`. -/
theorem rotation_eigenvector (h0 : T e₀ = c • e₀ + s • e₁) (h1 : T e₁ = (-s) • e₀ + c • e₁) :
    T (e₀ - Complex.I • e₁) = (c + s * Complex.I) • (e₀ - Complex.I • e₁) := by
  have hI : (c + s * Complex.I) * Complex.I = c * Complex.I - s := by
    linear_combination s * Complex.I_mul_I
  rw [map_sub, map_smul, h0, h1, smul_sub (c + s * Complex.I), smul_smul, hI]
  module

/-- `e₀ + i e₁` is an eigenvector of the rotation matrix with eigenvalue `c − i s`. -/
theorem rotation_eigenvector' (h0 : T e₀ = c • e₀ + s • e₁) (h1 : T e₁ = (-s) • e₀ + c • e₁) :
    T (e₀ + Complex.I • e₁) = (c - s * Complex.I) • (e₀ + Complex.I • e₁) := by
  have hI : (c - s * Complex.I) * Complex.I = c * Complex.I + s := by
    linear_combination (-s) * Complex.I_mul_I
  rw [map_add, map_smul, h0, h1, smul_add (c - s * Complex.I), smul_smul, hI]
  module

/-- `e₀ + z e₁` is nonzero, for a unit `e₀` orthogonal to `e₁`. -/
theorem add_smul_ne_zero (he₀ : ‖e₀‖ = 1) (he : ⟪e₀, e₁⟫_ℂ = 0) (z : ℂ) : e₀ + z • e₁ ≠ 0 := by
  intro h
  have h' := congrArg (fun y => ⟪e₀, y⟫_ℂ) h
  simp only [inner_add_right, inner_smul_right, he, mul_zero, add_zero, inner_zero_right,
    inner_self_of_norm_one he₀] at h'
  exact one_ne_zero h'

/-- An eigenvalue of the rotation matrix on `span{e₀, e₁}` is `c + i s` or `c − i s`. -/
theorem rotation_eigenvalue (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (he : ⟪e₀, e₁⟫_ℂ = 0)
    (h0 : T e₀ = c • e₀ + s • e₁) (h1 : T e₁ = (-s) • e₀ + c • e₁) {a b μ : ℂ}
    (hne : a • e₀ + b • e₁ ≠ 0) (hy : T (a • e₀ + b • e₁) = μ • (a • e₀ + b • e₁)) :
    μ = c + s * Complex.I ∨ μ = c - s * Complex.I := by
  have he' : ⟪e₁, e₀⟫_ℂ = 0 := inner_eq_zero_symm.mp he
  have h00 := inner_self_of_norm_one he₀
  have h11 := inner_self_of_norm_one he₁
  rw [map_add, map_smul, map_smul, h0, h1] at hy
  have E1 := congrArg (fun y => ⟪e₀, y⟫_ℂ) hy
  have E2 := congrArg (fun y => ⟪e₁, y⟫_ℂ) hy
  simp only [inner_add_right, inner_smul_right, smul_add, h00, h11, he, he', mul_zero, add_zero,
    zero_add, mul_one] at E1 E2
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (by rw [hc.1, hc.2, zero_smul, zero_smul, add_zero])
  have hprod : (μ - c) ^ 2 + s ^ 2 = 0 := by
    rcases hab with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination (-(μ - c)) * E1 + s * E2
    · apply mul_left_cancel₀ hb
      linear_combination (-s) * E1 - (μ - c) * E2
  have hfac : (μ - (c + s * Complex.I)) * (μ - (c - s * Complex.I)) = 0 := by
    linear_combination hprod - s ^ 2 * Complex.I_mul_I
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

end Rotation

variable [FiniteDimensional ℂ E] {P Q : E →L[ℂ] E}

/-- An eigenvector of `R_P R_Q` gives a nonzero eigenvector with the same eigenvalue in some block:
its orthogonal projection onto a block where it does not vanish. -/
theorem exists_block_eigenvector (hP : IsStarProjection P) (hQ : IsStarProjection Q) {n : ℕ}
    {V : Fin n → Submodule ℂ E} (hV : IsJordanDecomposition P Q V) {x : E} {μ : ℂ} (hx : x ≠ 0)
    (hμ : reflProd P Q x = μ • x) :
    ∃ i, ∃ y ∈ V i, y ≠ 0 ∧ reflProd P Q y = μ • y := by
  obtain ⟨-, hsup, hblock⟩ := hV
  have hex : ∃ i, (V i).starProjection x ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hx
    have hmem : x ∈ ⨅ i, (V i)ᗮ := by
      rw [Submodule.mem_iInf]
      exact fun i => (Submodule.starProjection_apply_eq_zero_iff (V i)).mp (hc i)
    rw [Submodule.iInf_orthogonal, hsup, Submodule.top_orthogonal_eq_bot] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  obtain ⟨i, hi⟩ := hex
  obtain ⟨hPV, hQV, -⟩ := hblock i
  have hyV := (V i).starProjection_apply_mem x
  have hzV : x - (V i).starProjection x ∈ (V i)ᗮ := (V i).sub_starProjection_mem_orthogonal x
  refine ⟨i, _, hyV, hi, ?_⟩
  have hTy := invariant_reflProd hPV hQV _ hyV
  have hTz := invariant_reflProd (invariant_orthogonal hP hPV) (invariant_orthogonal hQ hQV) _ hzV
  have hsplit : reflProd P Q ((V i).starProjection x) - μ • (V i).starProjection x =
      -(reflProd P Q (x - (V i).starProjection x) - μ • (x - (V i).starProjection x)) := by
    rw [map_sub, hμ]
    module
  have hl : reflProd P Q ((V i).starProjection x) - μ • (V i).starProjection x ∈ V i :=
    (V i).sub_mem hTy ((V i).smul_mem _ hyV)
  have hr : reflProd P Q ((V i).starProjection x) - μ • (V i).starProjection x ∈ (V i)ᗮ := by
    rw [hsplit]
    exact (V i)ᗮ.neg_mem ((V i)ᗮ.sub_mem hTz ((V i)ᗮ.smul_mem _ hzV))
  have h0 := (Submodule.mem_bot ℂ).mp ((Submodule.inf_orthogonal_eq_bot (V i)).le ⟨hl, hr⟩)
  exact sub_eq_zero.mp h0

omit [FiniteDimensional ℂ E] in
/-- A nonzero eigenvector gives an eigenvalue of the operator. -/
theorem hasEigenvalue_of_apply {T : E →L[ℂ] E} {x : E} {μ : ℂ} (hx : x ≠ 0) (h : T x = μ • x) :
    Module.End.HasEigenvalue (T : E →ₗ[ℂ] E) μ :=
  Module.End.hasEigenvalue_of_hasEigenvector (x := x) ⟨Module.End.mem_eigenspace_iff.mpr h, hx⟩

/-- **Clause 3 of the statement**: the eigenvalues of `R_P R_Q` are those the blocks contribute. -/
theorem hasEigenvalue_iff (hP : IsStarProjection P) (hQ : IsStarProjection Q) {n : ℕ}
    {V : Fin n → Submodule ℂ E} (hV : IsJordanDecomposition P Q V) (μ : ℂ) :
    Module.End.HasEigenvalue (reflProd P Q : E →ₗ[ℂ] E) μ ↔
      ∃ i, IsBlockEigenvalue P Q (V i) μ := by
  constructor
  · intro hμ
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hx1 : reflProd P Q x = μ • x := Module.End.mem_eigenspace_iff.mp hx.1
    obtain ⟨i, y, hyV, hy0, hy⟩ := exists_block_eigenvector hP hQ hV hx.2 hx1
    refine ⟨i, ?_⟩
    obtain ⟨hPV, hQV, hdim⟩ := hV.2.2 i
    rcases hdim with h1 | ⟨h2, θ, hθ, hang⟩
    · obtain ⟨ε, hε, hact⟩ := oneDim_act hP hQ h1 hPV hQV
      have hμε : μ = ε := by
        have h := hy.symm.trans (hact y hyV)
        exact smul_left_injective ℂ hy0 h
      subst hμε
      exact Or.inl ⟨h1, hε, hact⟩
    · refine Or.inr ⟨h2, θ, hθ, hang, ?_⟩
      obtain ⟨e₀, e₁, he₀, he₁, he, hspan, -, h0, h1⟩ := isRotationBlock hQ h2 hQV hθ hang
      rw [← hspan] at hyV
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hyV
      rw [exp_two_mul, exp_neg_two_mul]
      exact rotation_eigenvalue he₀ he₁ he h0 h1 hy0 hy
  · rintro ⟨i, h1 | ⟨h2, θ, hθ, hang, hμ⟩⟩
    · obtain ⟨hdim, -, hact⟩ := h1
      obtain ⟨⟨v, hvV⟩, hv0, -⟩ := finrank_eq_one_iff'.mp hdim
      exact hasEigenvalue_of_apply (fun h => hv0 (Subtype.ext h)) (hact v hvV)
    · obtain ⟨-, hQV, -⟩ := hV.2.2 i
      obtain ⟨e₀, e₁, he₀, -, he, -, -, h0, h1⟩ := isRotationBlock hQ h2 hQV hθ hang
      rcases hμ with rfl | rfl
      · rw [exp_two_mul]
        have hne : e₀ - Complex.I • e₁ ≠ 0 := by
          have := add_smul_ne_zero he₀ he (-Complex.I)
          rwa [neg_smul, ← sub_eq_add_neg] at this
        exact hasEigenvalue_of_apply hne (rotation_eigenvector h0 h1)
      · rw [exp_neg_two_mul]
        exact hasEigenvalue_of_apply (add_smul_ne_zero he₀ he Complex.I)
          (rotation_eigenvector' h0 h1)

end QCertBench.JORDANROT
