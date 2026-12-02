import QCertBench.SZEGEDYSPEC.Dims
import QCertBench.JORDANROT.Eigen

/-!
# SZEGEDYSPEC: the block's singular-value form, and the claims of §5

With `X = discrBlock v w`, `X_ij = ⟨v_i|w_j⟩`, `M = [[0, X], [X†, 0]]`:
* `mem_eigM_iff_block`: `(a, b) ∈ S_z` iff `Xb = za` and `X†a = zb`.
* `finrank_eigM_sv`: for `σ > 0`, `(a, b) ↦ b` and `b ↦ (σ⁻¹Xb, b)` identify `S_σ` with the
  `σ²`-eigenspace of `X†X` (a local derivation: the eigenvalues of `M` are `±` the singular values
  of `X`; block `svd`).
* `eigRow_exp`: `2cos²θ − 1 ∓ 2i cos θ sin θ = e^{∓2iθ}`.
* `inf_orth_eq_map`, `orth_inf_eq_map`: `A ∩ B^⊥ = {ã : X†a = 0}` and `A^⊥ ∩ B = {b̃ : Xb = 0}`.
* `singularForm`, `section5`: the clauses `SingularForm` and `Section5`.
-/

namespace QCertBench.SZEGEDYSPEC

open scoped InnerProductSpace ComplexConjugate
open Matrix
open QCertBench.JORDANROT (refl reflProd)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {v : ι → H} {w : κ → H}

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem discrBlock_mulVec (v : ι → H) (w : κ → H) (b : κ → ℂ) (i : ι) :
    (discrBlock v w *ᵥ b) i = ⟪v i, ∑ j, b j • w j⟫_ℂ := by
  simp only [mulVec, dotProduct, discrBlock, Matrix.of_apply, inner_sum, inner_smul_right]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem discrBlockH_mulVec (v : ι → H) (w : κ → H) (a : ι → ℂ) (j : κ) :
    ((discrBlock v w)ᴴ *ᵥ a) j = ⟪w j, ∑ i, a i • v i⟫_ℂ := by
  simp only [mulVec, dotProduct, conjTranspose_apply, discrBlock, Matrix.of_apply, inner_sum,
    inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← inner_conj_symm (w j) (v i)]
  rfl

theorem mem_eigM_iff_block (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {z : ℂ}
    {c : ι ⊕ κ → ℂ} :
    c ∈ eigM v w z ↔
      discrBlock v w *ᵥ (fun j => c (Sum.inr j)) = z • (fun i => c (Sum.inl i)) ∧
        (discrBlock v w)ᴴ *ᵥ (fun i => c (Sum.inl i)) = z • (fun j => c (Sum.inr j)) := by
  rw [eigM, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun j => ?_⟩
    · rw [discrBlock_mulVec, ← tildeB_apply, ← discr_mulVec_inl hv, h]
      rfl
    · rw [discrBlockH_mulVec, ← tildeA_apply, ← discr_mulVec_inr hw, h]
      rfl
  · rintro ⟨h1, h2⟩
    funext k
    rcases k with i | j
    · rw [discr_mulVec_inl hv, tildeB_apply, ← discrBlock_mulVec, h1]
      rfl
    · rw [discr_mulVec_inr hw, tildeA_apply, ← discrBlockH_mulVec, h2]
      rfl

/-- **Each `σ > 0` is an eigenvalue of `M` exactly when it is a singular value of `X`, with the same
multiplicity.** -/
theorem finrank_eigM_sv (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {σ : ℝ} (hσ : 0 < σ) :
    Module.finrank ℂ (eigM v w σ) = svMult (discrBlock v w) σ := by
  set X := discrBlock v w with hX
  have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ.ne'
  set E := Module.End.eigenspace (Matrix.toLin' (Xᴴ * X)) ((σ : ℂ) ^ 2) with hE
  let f : (ι ⊕ κ → ℂ) →ₗ[ℂ] (κ → ℂ) := LinearMap.funLeft ℂ ℂ Sum.inr
  have hf : ∀ c ∈ eigM v w σ, f c ∈ E := by
    intro c hc
    obtain ⟨h1, h2⟩ := (mem_eigM_iff_block hv hw).1 hc
    rw [hE, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    change Xᴴ *ᵥ (X *ᵥ (fun j => c (Sum.inr j))) = ((σ : ℂ) ^ 2) • (fun j => c (Sum.inr j))
    rw [h1, Matrix.mulVec_smul, h2, smul_smul, sq]
  let g : (κ → ℂ) →ₗ[ℂ] (ι ⊕ κ → ℂ) :=
    (LinearEquiv.sumArrowLequivProdArrow ι κ ℂ ℂ).symm.toLinearMap ∘ₗ
      (((σ : ℂ)⁻¹ • Matrix.toLin' X).prod LinearMap.id)
  have hg_inl : ∀ b i, g b (Sum.inl i) = (σ : ℂ)⁻¹ * (X *ᵥ b) i := by
    intro b i
    simp [g, LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl]
  have hg_inr : ∀ b j, g b (Sum.inr j) = b j := by
    intro b j
    simp [g, LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr]
  have hg : ∀ b ∈ E, g b ∈ eigM v w σ := by
    intro b hb
    rw [hE, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec] at hb
    have hl : (fun i => g b (Sum.inl i)) = (σ : ℂ)⁻¹ • (X *ᵥ b) := by
      funext i; rw [hg_inl]; rfl
    have hr : (fun j => g b (Sum.inr j)) = b := by funext j; rw [hg_inr]
    refine (mem_eigM_iff_block hv hw).2 ⟨?_, ?_⟩
    · rw [hl, hr, smul_smul, mul_inv_cancel₀ hσ0, one_smul]
    · rw [hl, hr, Matrix.mulVec_smul, hb, smul_smul]
      congr 1
      field_simp
  apply le_antisymm
  · refine LinearMap.finrank_le_finrank_of_injective (f := f.restrict hf) ?_
    refine (injective_iff_map_eq_zero _).2 fun c hc0 => ?_
    obtain ⟨c, hc⟩ := c
    have hb : (fun j => c (Sum.inr j)) = 0 := congrArg Subtype.val hc0
    obtain ⟨h1, -⟩ := (mem_eigM_iff_block hv hw).1 hc
    rw [hb, Matrix.mulVec_zero] at h1
    have ha : (fun i => c (Sum.inl i)) = 0 := ((smul_eq_zero.1 h1.symm).resolve_left hσ0)
    refine Subtype.ext (funext fun k => ?_)
    rcases k with i | j
    · exact congrFun ha i
    · exact congrFun hb j
  · refine LinearMap.finrank_le_finrank_of_injective (f := g.restrict hg) ?_
    refine (injective_iff_map_eq_zero _).2 fun b hb0 => ?_
    obtain ⟨b, hb⟩ := b
    have h := congrArg Subtype.val hb0
    refine Subtype.ext (funext fun j => ?_)
    have := congrFun h (Sum.inr j)
    simpa [LinearMap.restrict_apply, hg_inr] using this

/-- `2cos²θ − 1 ∓ 2i cos θ sin θ = e^{∓2iθ}` for `θ ∈ (0, π/2)`. -/
theorem eigRow_exp {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    eigRow2 (Real.cos θ) = Complex.exp (-(2 * θ : ℝ) * Complex.I) ∧
      eigRow3 (Real.cos θ) = Complex.exp ((2 * θ : ℝ) * Complex.I) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hs : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [← Real.sin_sq, Real.sqrt_sq hsin.le]
  have hneg : (-(2 * θ : ℝ) : ℂ) * Complex.I = ((-(2 * θ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [eigRow2, hs, hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_two_mul, Real.sin_two_mul]
    push_cast
    ring
  · rw [eigRow3, hs, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_two_mul, Real.sin_two_mul]
    push_cast
    ring

omit [DecidableEq ι] [DecidableEq κ] in
theorem linearCombination_injective (hu : Orthonormal ℂ (v : ι → H)) :
    Function.Injective (Fintype.linearCombination ℂ v) := by
  intro a a' h
  funext i
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply] at h
  rw [← hu.inner_right_fintype a i, ← hu.inner_right_fintype a' i, h]

omit [DecidableEq κ] in
/-- `A ∩ B^⊥ = {ã : X†a = 0}`. -/
theorem inf_orth_eq_map (hv : Orthonormal ℂ v) :
    spanOf v ⊓ (spanOf w)ᗮ =
      (LinearMap.ker (Matrix.toLin' (discrBlock v w)ᴴ)).map (Fintype.linearCombination ℂ v) := by
  ext x
  rw [Submodule.mem_inf, Submodule.mem_map, mem_orthogonal_iff]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨fun i => ⟪v i, x⟫_ℂ, ?_, ?_⟩
    · rw [LinearMap.mem_ker, Matrix.toLin'_apply]
      funext j
      rw [discrBlockH_mulVec, ← proj_eq_sum, proj_of_mem hv hA, hB]
      rfl
    · rw [Fintype.linearCombination_apply, ← proj_eq_sum, proj_of_mem hv hA]
  · rintro ⟨a, ha, rfl⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at ha
    rw [Fintype.linearCombination_apply]
    refine ⟨mem_spanOf_iff.2 ⟨a, rfl⟩, fun j => ?_⟩
    rw [← discrBlockH_mulVec, ha]
    rfl

omit [DecidableEq ι] in
/-- `A^⊥ ∩ B = {b̃ : Xb = 0}`. -/
theorem orth_inf_eq_map (hw : Orthonormal ℂ w) :
    (spanOf v)ᗮ ⊓ spanOf w =
      (LinearMap.ker (Matrix.toLin' (discrBlock v w))).map (Fintype.linearCombination ℂ w) := by
  ext x
  rw [Submodule.mem_inf, Submodule.mem_map, mem_orthogonal_iff]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨fun j => ⟪w j, x⟫_ℂ, ?_, ?_⟩
    · rw [LinearMap.mem_ker, Matrix.toLin'_apply]
      funext i
      rw [discrBlock_mulVec, ← proj_eq_sum, proj_of_mem hw hB, hA]
      rfl
    · rw [Fintype.linearCombination_apply, ← proj_eq_sum, proj_of_mem hw hB]
  · rintro ⟨b, hb, rfl⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hb
    rw [Fintype.linearCombination_apply]
    refine ⟨fun i => ?_, mem_spanOf_iff.2 ⟨b, rfl⟩⟩
    rw [← discrBlock_mulVec, hb]
    rfl

/-- **The block's form through singular values.** -/
theorem singularForm (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) : SingularForm v w := by
  have hdim := dimensions hv hw
  have hs : Module.finrank ℂ (spanOf v ⊓ (spanOf w)ᗮ : Submodule ℂ H) =
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (discrBlock v w)ᴴ)) := by
    rw [inf_orth_eq_map hv,
      finrank_map_of_injOn _ _ (linearCombination_injective hv).injOn]
  have ht : Module.finrank ℂ ((spanOf v)ᗮ ⊓ spanOf w : Submodule ℂ H) =
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (discrBlock v w))) := by
    rw [orth_inf_eq_map hw,
      finrank_map_of_injOn _ _ (linearCombination_injective hw).injOn]
  refine ⟨fun σ hσ => finrank_eigM_sv hv hw hσ, ?_, fun θ h0 h1 => eigRow_exp h0 h1,
    eigOn_neg_one_perp hv hw, hs, ht, ?_⟩
  · rw [finrank_inf hv hw, ← finrank_eigM_sv hv hw one_pos, Complex.ofReal_one]
  · have : FiniteDimensional ℂ (spanOf v ⊓ (spanOf w)ᗮ : Submodule ℂ H) := by
      rw [inf_orth_eq_map hv]
      infer_instance
    have : FiniteDimensional ℂ ((spanOf v)ᗮ ⊓ spanOf w : Submodule ℂ H) := by
      rw [orth_inf_eq_map hw]
      infer_instance
    have hbot : (spanOf v ⊓ (spanOf w)ᗮ) ⊓ ((spanOf v)ᗮ ⊓ spanOf w) = ⊥ := by
      refine eq_bot_iff.2 fun x hx => ?_
      have := (Submodule.inf_orthogonal_eq_bot (spanOf v)).le ⟨hx.1.1, hx.2.1⟩
      exact this
    have h := Submodule.finrank_sup_add_finrank_inf_eq (spanOf v ⊓ (spanOf w)ᗮ)
      ((spanOf v)ᗮ ⊓ spanOf w)
    rw [hbot, finrank_bot, add_zero, ← eigOn_neg_one_perp hv hw, hdim.2.2, hs, ht] at h
    exact h

/-- **The claims of §5.** -/
theorem section5 (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) : Section5 v w := by
  have hreflA : ∀ x ∈ spanOf v, refl (proj v) x = x := fun x hx => by
    rw [refl_proj_eq, proj_of_mem hv hx]; module
  have hreflA' : ∀ x ∈ (spanOf v)ᗮ, refl (proj v) x = -x := fun x hx => by
    rw [refl_proj_eq, proj_of_mem_orthogonal hv hx]; simp
  have hreflB : ∀ x ∈ spanOf w, refl (proj w) x = x := fun x hx => by
    rw [refl_proj_eq, proj_of_mem hw hx]; module
  have hreflB' : ∀ x ∈ (spanOf w)ᗮ, refl (proj w) x = -x := fun x hx => by
    rw [refl_proj_eq, proj_of_mem_orthogonal hw hx]; simp
  refine ⟨fun x hx => proj_of_mem hv hx, fun x hx => proj_of_mem_orthogonal hv hx,
    fun x hx => proj_of_mem hw hx, fun x hx => proj_of_mem_orthogonal hw hx,
    hreflA, hreflA', hreflB, hreflB', fun x hx => walkOp_idle hv hw hx,
    fun z hz => eigenspace_le_sup z hz, ?_, fun z hz => eig_real hv hw hz,
    fun z => finrank_eigM_neg hv hw z⟩
  rw [tilde, Fintype.range_linearCombination, Set.Sum.elim_range, Submodule.span_union]
  rfl

end QCertBench.SZEGEDYSPEC
