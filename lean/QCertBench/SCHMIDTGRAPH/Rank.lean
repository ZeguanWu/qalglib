import QCertBench.SCHMIDTGRAPH.Forms

/-!
# SCHMIDTGRAPH: ranks through distinct graph-basis vectors

For a linear map `F : 𝔽₂^K → 𝔽₂^W` and a graph `H` on `W`, `R = Σ_v |F v⟩_H⟨F v|` (the graph-basis vector
`σ_z^{supp(F v)}|H⟩`) is `|ker F|` times the projection `P` onto the distinct vectors `|w⟩_H`, `w ∈ im F`,
which are orthonormal (item GRAPHBASIS). So `range R = span{|w⟩_H}`, `rank R = |im F| = 2^{rank F}` and
`R² = |ker F| R`. This is HEB04 Eqs. (81)–(84) (with the count of distinct vectors, GS-7).
-/

namespace QCertBench.SCHMIDTGRAPH

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.DENSITY

open scoped InnerProductSpace

noncomputable section

/-! ## Matrix rank on the register -/

lemma rank_eq_finrank_range {W : Type*} [Fintype W] [DecidableEq W] (M : VOp W) :
    M.rank = Module.finrank ℂ (LinearMap.range (vact M : VState W →ₗ[ℂ] VState W)) := by
  rw [Matrix.rank_eq_finrank_range_toLin M (EuclideanSpace.basisFun (VQubits W) ℂ).toBasis
    (EuclideanSpace.basisFun (VQubits W) ℂ).toBasis, ← Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rfl

/-! ## The vectors `|w⟩_H` -/

section Vectors

variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

omit [DecidableEq W] in
lemma vecSupp_injective : Function.Injective (vecSupp : (W → ZMod 2) → Finset W) := by
  intro w w' h
  funext i
  have hi := congrArg (fun s => i ∈ s) h
  simp only [mem_vecSupp, eq_iff_iff] at hi
  have hw : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases hw (w i) with h1 | h1 <;> rcases hw (w' i) with h2 | h2 <;> simp_all

lemma orthonormal_vecBasis :
    Orthonormal ℂ (fun w : W → ZMod 2 => graphBasis H (vecSupp w)) := by
  have h := (graphONB' H).orthonormal
  rw [coe_graphONB'] at h
  exact h.comp _ vecSupp_injective

lemma vact_ketbra (b ψ : VState W) : vact (ketbra b) ψ = ⟪b, ψ⟫_ℂ • b := by
  ext x
  rw [vact_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply]
  simp only [ketbra, Matrix.of_apply, RCLike.inner_apply, mul_assoc, ← Finset.mul_sum]
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun y _ => mul_comm _ _

/-- The projection onto the `|w⟩_H` for `w` in a set `T`. -/
def projSum (T : Finset (W → ZMod 2)) : VOp W :=
  ∑ w ∈ T, ketbra (graphBasis H (vecSupp w))

lemma vact_projSum (T : Finset (W → ZMod 2)) (ψ : VState W) :
    vact (projSum H T) ψ = ∑ w ∈ T, ⟪graphBasis H (vecSupp w), ψ⟫_ℂ • graphBasis H (vecSupp w) := by
  rw [projSum, vact_sum, _root_.sum_apply]
  exact Finset.sum_congr rfl fun w _ => vact_ketbra _ _

lemma vact_projSum_basis (T : Finset (W → ZMod 2)) (w : W → ZMod 2) :
    vact (projSum H T) (graphBasis H (vecSupp w)) =
      if w ∈ T then graphBasis H (vecSupp w) else 0 := by
  rw [vact_projSum]
  have ho := orthonormal_vecBasis H
  simp only [orthonormal_iff_ite.1 ho, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']

lemma projSum_mul_self (T : Finset (W → ZMod 2)) : projSum H T * projSum H T = projSum H T := by
  apply Matrix.toEuclideanCLM.injective
  ext1 ψ
  show vact (projSum H T * projSum H T) ψ = vact (projSum H T) ψ
  rw [vact_mul_apply, vact_projSum H T ψ, map_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [map_smul, vact_projSum_basis, ite_eq_left hw]

lemma range_projSum (T : Finset (W → ZMod 2)) :
    LinearMap.range (vact (projSum H T) : VState W →ₗ[ℂ] VState W) =
      Submodule.span ℂ ((fun w => graphBasis H (vecSupp w)) '' (T : Set (W → ZMod 2))) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨ψ, rfl⟩ := LinearMap.mem_range.1 hx
    show vact (projSum H T) ψ ∈ _
    rw [vact_projSum]
    exact Submodule.sum_mem _ fun w hw =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hw, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    refine LinearMap.mem_range.2 ⟨graphBasis H (vecSupp w), ?_⟩
    show vact (projSum H T) _ = _
    rw [vact_projSum_basis, ite_eq_left (Finset.mem_coe.1 hw)]

lemma finrank_range_projSum (T : Finset (W → ZMod 2)) :
    Module.finrank ℂ (LinearMap.range (vact (projSum H T) : VState W →ₗ[ℂ] VState W)) = T.card := by
  have li : LinearIndependent ℂ (fun x : (T : Set (W → ZMod 2)) => graphBasis H (vecSupp x.1)) :=
    (orthonormal_vecBasis H).linearIndependent.comp _ Subtype.val_injective
  rw [range_projSum, Set.image_eq_range, finrank_span_eq_card li]
  simp

end Vectors

/-! ## Sums over a linear map -/

section Linear

variable {W K : Type*} [Fintype W] [DecidableEq W] [Fintype K] [DecidableEq K]
  (H : SimpleGraph W) [DecidableRel H.Adj] (F : (K → ZMod 2) →ₗ[ZMod 2] (W → ZMod 2))

/-- The kernel of `F` as a finset. -/
def kerSet : Finset (K → ZMod 2) := Finset.univ.filter fun v => F v = 0

/-- The image of `F` as a finset. -/
def imSet : Finset (W → ZMod 2) := Finset.univ.image F

omit [DecidableEq W] in
lemma card_fiber {w : W → ZMod 2} (hw : w ∈ imSet F) :
    (Finset.univ.filter fun v => F v = w).card = (kerSet F).card := by
  obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.1 hw
  refine Finset.card_nbij' (fun v => v - v₀) (fun v => v + v₀) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    simp [kerSet, map_sub, hv]
  · intro v hv
    simp only [kerSet, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    simp [map_add, hv]
  · intro v _
    simp
  · intro v _
    simp

lemma sum_eq_ker_smul :
    ∑ v, ketbra (graphBasis H (vecSupp (F v))) = ((kerSet F).card : ℂ) • projSum H (imSet F) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := imSet F) (g := F)
    (fun v _ => Finset.mem_image_of_mem F (Finset.mem_univ v)), projSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2], Finset.sum_const,
    card_fiber F hw, ← Nat.cast_smul_eq_nsmul ℂ]

omit [DecidableEq W] in
lemma card_imSet : (imSet F).card = 2 ^ Module.finrank (ZMod 2) (LinearMap.range F) := by
  classical
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range F)
  rw [ZMod.card] at h
  rw [← h, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun w => ⟨w.1, by
        obtain ⟨v, -, hv⟩ := Finset.mem_image.1 w.2
        exact LinearMap.mem_range.2 ⟨v, hv⟩⟩
      invFun := fun w => ⟨w.1, by
        obtain ⟨v, hv⟩ := LinearMap.mem_range.1 w.2
        exact Finset.mem_image.2 ⟨v, Finset.mem_univ _, hv⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [DecidableEq W] in
lemma card_kerSet_mul : (kerSet F).card * (imSet F).card = 2 ^ Fintype.card K := by
  classical
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker F)
  rw [ZMod.card] at h
  have hk : (kerSet F).card = Fintype.card (LinearMap.ker F) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun v => ⟨v.1, LinearMap.mem_ker.2 (Finset.mem_filter.1 v.2).2⟩
        invFun := fun v => ⟨v.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, LinearMap.mem_ker.1 v.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hk, h, card_imSet, ← pow_add, add_comm, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card]

end Linear

end

end QCertBench.SCHMIDTGRAPH
