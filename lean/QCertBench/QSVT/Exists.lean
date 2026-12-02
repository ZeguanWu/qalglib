import QCertBench.QSVT.Basic

/-!
# QSVT: Definition 11's existence claim

"By singular value decomposition we know that there exist …" (GSLW Definition 11). Item `SVD` has the
decomposition on matrices, with unsorted values and families that are not bases of `img Π`, so it is not
Definition 11's. This module takes Mathlib's spectral theorem for `A†A` on `img Π`, whose eigenvalues
come sorted, puts `ψ̃_i = Aψ_i/ς_i` for `ς_i > 0`, and extends these to a basis of `img Π̃`.

`exists_cut`: a decreasing `g ≥ 0` that vanishes at `d` is positive exactly before some `r ≤ d`.
-/

namespace QCertBench.QSVT

open scoped InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

/-- A decreasing function that is `0` at `d` is nonzero before some `r ≤ d` and `0` from `r` on. -/
theorem exists_cut {g : ℕ → ℝ} (hg : Antitone g) (hpos : ∀ i, 0 ≤ g i) {d : ℕ} (hd : g d = 0) :
    ∃ r ≤ d, (∀ i < r, 0 < g i) ∧ ∀ i, r ≤ i → g i = 0 := by
  classical
  have hex : ∃ i, g i = 0 := ⟨d, hd⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hd, fun i hi => ?_, fun i hi => ?_⟩
  · exact lt_of_le_of_ne (hpos i) (Ne.symm (Nat.find_min hex hi))
  · exact le_antisymm ((hg hi).trans (Nat.find_spec hex).le) (hpos i)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- An orthonormal basis of a subspace, as a function `ℕ → E`, `0` past the end. -/
def basisFn {V : Submodule ℂ E} {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ V) : ℕ → E :=
  fun i => if h : i < d then (b ⟨i, h⟩ : E) else 0

theorem basisFn_fin {V : Submodule ℂ E} {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ V) (i : Fin d) :
    basisFn b i = (b i : E) := by
  simp [basisFn]

theorem basisFn_orth {V : Submodule ℂ E} {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ V) :
    Orthonormal ℂ (fun i : Fin d => basisFn b i) := by
  have : (fun i : Fin d => basisFn b i) = fun i => ((b i : V) : E) := by
    funext i; exact basisFn_fin b i
  rw [this]
  exact b.orthonormal.comp_linearIsometry V.subtypeₗᵢ

theorem basisFn_span {V : Submodule ℂ E} {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ V) :
    Submodule.span ℂ (Set.range fun i : Fin d => basisFn b i) = V := by
  have hfun : (fun i : Fin d => basisFn b i) = V.subtype ∘ b := by
    funext i; exact basisFn_fin b i
  rw [hfun, Set.range_comp, ← Submodule.map_span, ← b.coe_toBasis, b.toBasis.span_eq]
  simp

/-- **GSLW Definition 11**, for any `A` with `A = AΠ` and values in `img Π̃`. -/
theorem exists_svd (Pi Pit A : E →L[ℂ] E) (hP : IsStarProjection Pi) (_hPt : IsStarProjection Pit)
    (hAP : A * Pi = A) (hPA : Pit * A = A) :
    ∃ (d dt : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E), IsSVD Pi Pit A d dt ς ψ ψt := by
  set V : Submodule ℂ E := LinearMap.range (Pi : E →ₗ[ℂ] E) with hV
  set W : Submodule ℂ E := LinearMap.range (Pit : E →ₗ[ℂ] E) with hW
  have hsaA : ((star A * A : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric := by
    intro x y
    show ⟪star A (A x), y⟫_ℂ = ⟪x, star A (A y)⟫_ℂ
    rw [inner_star_left, inner_star_right]
  have hinv : ∀ v ∈ V, ((star A * A : E →L[ℂ] E) : E →ₗ[ℂ] E) v ∈ V := by
    intro v _
    have hstar : star A = Pi * star A := by
      conv_lhs => rw [← hAP]
      rw [star_mul, hP.isSelfAdjoint.star_eq]
    refine ⟨star A (A v), ?_⟩
    have := congrArg (fun T : E →L[ℂ] E => T (A v)) hstar
    exact this.symm
  have hsym := hsaA.restrict_invariant hinv
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank ℂ V = d := ⟨_, rfl⟩
  obtain ⟨dt, hdt⟩ : ∃ dt, Module.finrank ℂ W = dt := ⟨_, rfl⟩
  let b := hsym.eigenvectorBasis hd
  let lam := hsym.eigenvalues hd
  have hanti : Antitone lam := hsym.eigenvalues_antitone hd
  let ψ : ℕ → E := basisFn b
  have hψfin : ∀ i : Fin d, ψ i = (b i : E) := basisFn_fin b
  have hψ_mem : ∀ i, i < d → ψ i ∈ V := by
    intro i hi
    have := hψfin ⟨i, hi⟩
    simp only at this
    rw [this]
    exact (b ⟨i, hi⟩).2
  have hgram : ∀ i : Fin d, star A (A (ψ i)) = ((lam i : ℝ) : ℂ) • ψ i := by
    intro i
    have h2 := congrArg (Subtype.val) (hsym.apply_eigenvectorBasis hd i)
    rw [hψfin]
    exact h2
  have hψ_orth : Orthonormal ℂ (fun i : Fin d => ψ i) := basisFn_orth b
  have hψ_inner : ∀ i j, i < d → j < d → ⟪ψ i, ψ j⟫_ℂ = if i = j then 1 else 0 := by
    intro i j hi hj
    have := (orthonormal_iff_ite.mp hψ_orth) ⟨i, hi⟩ ⟨j, hj⟩
    simpa [Fin.ext_iff] using this
  -- the images under `A`
  have himg : ∀ i (hi : i < d) j (hj : j < d),
      ⟪A (ψ i), A (ψ j)⟫_ℂ = if i = j then ((lam ⟨j, hj⟩ : ℝ) : ℂ) else 0 := by
    intro i hi j hj
    have h1 : ⟪A (ψ i), A (ψ j)⟫_ℂ = ⟪ψ i, star A (A (ψ j))⟫_ℂ := by rw [inner_star_right]
    rw [h1, hgram ⟨j, hj⟩]
    simp only [inner_smul_right]
    rw [hψ_inner i j hi hj]
    split_ifs <;> simp
  have hlam : ∀ i (hi : i < d), lam ⟨i, hi⟩ = ‖A (ψ i)‖ ^ 2 := by
    intro i hi
    have h1 := himg i hi i hi
    rw [inner_self_eq_norm_sq_to_K] at h1
    have h2 : ((‖A (ψ i)‖ : ℝ) : ℂ) ^ 2 = ((lam ⟨i, hi⟩ : ℝ) : ℂ) := by simpa using h1
    exact Complex.ofReal_injective (by push_cast; exact h2.symm)
  let lamN : ℕ → ℝ := fun i => if h : i < d then lam ⟨i, h⟩ else 0
  have hlamN : ∀ i (hi : i < d), lamN i = ‖A (ψ i)‖ ^ 2 := by
    intro i hi
    simp [lamN, hi, hlam i hi]
  have hlamN0 : ∀ i, 0 ≤ lamN i := by
    intro i
    by_cases hi : i < d
    · rw [hlamN i hi]; positivity
    · simp [lamN, hi]
  have hlamN_anti : Antitone lamN := by
    intro i j hij
    by_cases hj : j < d
    · have hi : i < d := lt_of_le_of_lt hij hj
      simp only [lamN, hi, hj, dite_true]
      exact hanti (Fin.mk_le_mk.mpr hij)
    · have : lamN j = 0 := by simp [lamN, hj]
      rw [this]; exact hlamN0 i
  let ς : ℕ → ℝ := fun i => √(lamN i)
  have hς0 : ∀ i, 0 ≤ ς i := fun i => Real.sqrt_nonneg _
  have hς_anti : Antitone ς := fun i j hij => Real.sqrt_le_sqrt (hlamN_anti hij)
  have hς_norm : ∀ i, i < d → ς i = ‖A (ψ i)‖ := by
    intro i hi
    show √(lamN i) = _
    rw [hlamN i hi, Real.sqrt_sq (norm_nonneg _)]
  have hςd : ς d = 0 := by simp [ς, lamN]
  obtain ⟨r, hrd, hrpos, hrzero⟩ := exists_cut hς_anti hς0 hςd
  -- the left vectors of positive value
  have hmem : ∀ x, A x ∈ W := fun x => ⟨A x, congrArg (fun T : E →L[ℂ] E => T x) hPA⟩
  let u : Fin r → W := fun i => ⟨((ς i : ℂ)⁻¹) • A (ψ i), W.smul_mem _ (hmem _)⟩
  have hrd' : ∀ i : Fin r, (i : ℕ) < d := fun i => lt_of_lt_of_le i.2 hrd
  have hς_ne : ∀ i : Fin r, (ς i : ℂ) ≠ 0 := fun i => by
    exact_mod_cast (hrpos i i.2).ne'
  have hu_inner : ∀ i j : Fin r, ⟪u i, u j⟫_ℂ = if i = j then 1 else 0 := by
    intro i j
    rw [Submodule.coe_inner]
    show ⟪((ς i : ℂ)⁻¹) • A (ψ i), ((ς j : ℂ)⁻¹) • A (ψ j)⟫_ℂ = _
    rw [inner_smul_left, inner_smul_right, himg i (hrd' i) j (hrd' j)]
    by_cases hij : i = j
    · subst hij
      have hc : ((lam ⟨i, hrd' i⟩ : ℝ) : ℂ) = (ς i : ℂ) * (ς i : ℂ) := by
        have h1 := hlam i (hrd' i)
        rw [h1, ← hς_norm i (hrd' i)]
        push_cast
        ring
      simp only [ite_true]
      rw [hc, map_inv₀, Complex.conj_ofReal]
      field_simp [hς_ne i]
    · have hne : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
      simp [hne, hij]
  have hu_orth : Orthonormal ℂ u := orthonormal_iff_ite.mpr hu_inner
  have hrdt : r ≤ dt := by
    have := hu_orth.linearIndependent.fintype_card_le_finrank
    simpa [hdt] using this
  let v : Fin dt → W := fun i => if h : (i : ℕ) < r then u ⟨i, h⟩ else 0
  have hv : Orthonormal ℂ (({i : Fin dt | (i : ℕ) < r} : Set (Fin dt)).domRestrict v) := by
    refine orthonormal_iff_ite.mpr ?_
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : (i : ℕ) < r := hi
    have hj' : (j : ℕ) < r := hj
    have hvi : v i = u ⟨i, hi'⟩ := dite_eq_left hi'
    have hvj : v j = u ⟨j, hj'⟩ := dite_eq_left hj'
    show ⟪v i, v j⟫_ℂ = _
    rw [hvi, hvj, hu_inner]
    simp [Fin.ext_iff]
  obtain ⟨b', hb'⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ)
    (E := W) (ι := Fin dt) (by simp [hdt]) hv
  let ψt : ℕ → E := basisFn b'
  have hψt : ∀ i (hi : i < r), ψt i = ((ς i : ℂ)⁻¹) • A (ψ i) := by
    intro i hi
    have hidt : i < dt := lt_of_lt_of_le hi hrdt
    have h1 := hb' ⟨i, hidt⟩ hi
    have h2 : ψt i = (b' ⟨i, hidt⟩ : E) := basisFn_fin b' ⟨i, hidt⟩
    rw [h2, h1]
    simp [v, hi, u]
  -- the action of `A` on the right vectors
  have hAψ : ∀ i, i < d → A (ψ i) = (ς i : ℂ) • ψt i := by
    intro i hi
    by_cases hir : i < r
    · have hc : (ς i : ℂ) ≠ 0 := by exact_mod_cast (hrpos i hir).ne'
      rw [hψt i hir, smul_smul, mul_inv_cancel₀ hc, one_smul]
    · have h0 : ς i = 0 := hrzero i (not_lt.mp hir)
      have h1 : ‖A (ψ i)‖ = 0 := by rw [← hς_norm i hi, h0]
      rw [norm_eq_zero.mp h1, h0]
      simp
  have hzero : ∀ i, min d dt ≤ i → ς i = 0 := fun i hi =>
    hrzero i (le_trans (le_min hrd hrdt) hi)
  have hspan : Submodule.span ℂ (Set.range fun i : Fin d => ψ i) = V := basisFn_span b
  have hfix : ∀ i, i < d → Pi (ψ i) = ψ i := by
    intro i hi
    obtain ⟨y, hy⟩ := hψ_mem i hi
    have hy' : Pi y = ψ i := hy
    rw [← hy', proj_proj hP]
  have hAeq : A = ∑ i ∈ Finset.range (min d dt),
      (ς i : ℂ) • InnerProductSpace.rankOne ℂ (ψt i) (ψ i) := by
    ext x
    have hx : A x = A (Pi x) := (congrArg (fun T : E →L[ℂ] E => T x) hAP).symm
    have hPx : Pi x = ∑ i ∈ Finset.range d, ⟪ψ i, x⟫_ℂ • ψ i := by
      have hm : Pi x ∈ Submodule.span ℂ (Set.range fun i : Fin d => ψ i) := by
        rw [hspan]; exact ⟨x, rfl⟩
      conv_lhs => rw [expand_of_mem_span hψ_orth hm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← proj_inner hP, hfix i (Finset.mem_range.mp hi)]
    rw [hx, hPx, map_sum, _root_.sum_apply]
    symm
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_left _ _))
    · intro i hi
      obtain ⟨hd', hm⟩ := Finset.mem_sdiff.mp hi
      have h0 : ς i = 0 := hzero i (not_lt.mp fun hlt => hm (Finset.mem_range.mpr hlt))
      rw [map_smul, hAψ i (Finset.mem_range.mp hd'), h0]
      simp
    · intro i hi
      rw [map_smul, hAψ i (lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_left _ _)), smul_comm]
      simp [InnerProductSpace.rankOne_apply]
  exact ⟨d, dt, ς, ψ, ψt, hψ_orth, hspan, basisFn_orth b', basisFn_span b', hς0, hς_anti, hzero,
    hAeq⟩

/-- **GSLW Definition 11**: every `A = Π̃UΠ` has a singular value decomposition. -/
theorem definition11 : Definition11 E := by
  intro U Pi Pit _ hP hPt
  refine exists_svd Pi Pit (Pit * U * Pi) hP hPt ?_ ?_
  · rw [mul_assoc, hP.isIdempotentElem.eq]
  · rw [← mul_assoc, ← mul_assoc, hPt.isIdempotentElem.eq]

end

end QCertBench.QSVT
