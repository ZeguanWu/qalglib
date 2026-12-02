import QCertBench.SCHMIDTGRAPH.Stab

/-!
# SCHMIDTGRAPH: range, ranks, the flat spectrum and Eq. (133)

* `ρ^A_G = c_A P_A` and `tr_A[|G⟩⟨G|] = c_B P_B`, with `P` the projection onto the distinct vectors
  `|Γ′B′⟩_{G[A]}` (resp. `U(z)|G − A⟩`) and `c ≠ 0` (Eqs. (41), (117) and `Rank`).
* `RangeSpan` (Eq. (115)), `SchmidtRank` (HEB04 Eq. (43); HDERVB06 Eq. (132)): `rank = |im Γ| = 2^{rank Γ}`.
* `FlatSpectrum` from Eq. (114).
* `StabilizerRank` (Eq. (133)): comparing `ρ² = c_A ρ` (from the projection) with `ρ² = (|𝒮_A|/2^{|A|}) ρ`
  (Eq. (114)) gives `|𝒮_A| · |im Γ| = 2^{|A|}`; HDERVB06 reaches it through the trace of a projection
  (Eq. (135)).
-/

namespace QCertBench.SCHMIDTGRAPH

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.DENSITY

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## The two sides as multiples of projections -/

lemma rhoA_eq_proj (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    rhoA G A = (((2 : ℂ) ^ Fintype.card {b // b ∉ A})⁻¹ * (kerSet (cutMat G A).mulVecLin).card) •
      projSum (inducedIn G A) (imSet (cutMat G A).mulVecLin) := by
  rw [basisForm_apply, ← smul_smul, ← sum_eq_ker_smul]
  rfl

lemma rhoB_eq_proj (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    rhoB G A = (((2 : ℂ) ^ A.card)⁻¹ * (kerSet (cutMat G A).vecMulLinear).card) •
      projSum (inducedOut G A) (imSet (cutMat G A).vecMulLinear) := by
  rw [reducedStateB_apply, ← smul_smul, ← sum_eq_ker_smul]
  rfl

lemma kerSet_card_pos {K W : Type*} [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W]
    (F : (K → ZMod 2) →ₗ[ZMod 2] (W → ZMod 2)) : 0 < (kerSet F).card :=
  Finset.card_pos.2 ⟨0, by simp [kerSet]⟩

lemma coef_ne_zero (k m : ℕ) (hm : 0 < m) : ((2 : ℂ) ^ k)⁻¹ * (m : ℂ) ≠ 0 :=
  mul_ne_zero (inv_ne_zero (pow_ne_zero _ two_ne_zero)) (Nat.cast_ne_zero.2 hm.ne')

lemma range_smul_proj {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (T : Finset (W → ZMod 2)) {c : ℂ} (hc : c ≠ 0) :
    LinearMap.range (vact (c • projSum H T) : VState W →ₗ[ℂ] VState W) =
      LinearMap.range (vact (projSum H T) : VState W →ₗ[ℂ] VState W) := by
  rw [vact_smul, ContinuousLinearMap.coe_smul, LinearMap.range_smul _ _ hc]

lemma rank_smul_proj {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (T : Finset (W → ZMod 2)) {c : ℂ} (hc : c ≠ 0) : (c • projSum H T).rank = T.card := by
  rw [rank_eq_finrank_range, range_smul_proj H T hc, finrank_range_projSum]

lemma range_cutKet (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    Set.range (cutKet G A) = (fun w => graphBasis (inducedIn G A) (vecSupp w)) ''
      (imSet (cutMat G A).mulVecLin : Set ({a // a ∈ A} → ZMod 2)) := by
  rw [imSet, Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
  rfl

/-! ## The claims -/

/-- **HDERVB06 Eq. (115).** -/
theorem rangeSpan_apply (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    LinearMap.range (vact (rhoA G A) : VState {a // a ∈ A} →ₗ[ℂ] VState {a // a ∈ A}) =
      Submodule.span ℂ (Set.range (cutKet G A)) := by
  rw [rhoA_eq_proj, range_smul_proj _ _ (coef_ne_zero _ _ (kerSet_card_pos _)), range_projSum,
    range_cutKet]

lemma rank_rhoA (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    (rhoA G A).rank = 2 ^ (cutMat G A).rank := by
  rw [rhoA_eq_proj, rank_smul_proj _ _ (coef_ne_zero _ _ (kerSet_card_pos _)), card_imSet]
  rfl

lemma rank_rhoB (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    (rhoB G A).rank = 2 ^ (cutMat G A).rank := by
  rw [rhoB_eq_proj, rank_smul_proj _ _ (coef_ne_zero _ _ (kerSet_card_pos _)), card_imSet,
    ← Matrix.mulVecLin_transpose, ← Matrix.rank_transpose (cutMat G A)]
  rfl

/-- **HEB04 Eq. (43) and HDERVB06 Eq. (132).** -/
theorem schmidtRank_apply (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    (rhoB G A).rank = 2 ^ (cutMat G A).rank ∧ Nat.log 2 (rhoB G A).rank = (cutMat G A).rank ∧
      (rhoA G A).rank = 2 ^ (cutMat G A).rank ∧ Nat.log 2 (rhoA G A).rank = (cutMat G A).rank := by
  rw [rank_rhoA, rank_rhoB, Nat.log_pow (by norm_num)]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The flat spectrum.** -/
theorem flatSpectrum_apply (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) {n : ℕ}
    (e : V ≃ Fin n) (μ : ℂ) (v : VState {a // a ∈ A}) (hv : v ≠ 0)
    (h : vact (rhoA G A) v = μ • v) :
    μ = 0 ∨ μ = (stabA G A e).ncard / (2 : ℂ) ^ A.card := by
  have h2 := congrArg (fun M => vact M v) (projectorForm_apply G A e)
  simp only [vact_mul_apply, h, map_smul, vact_smul, ContinuousLinearMap.smul_apply, smul_smul] at h2
  have h3 : (μ * μ - (stabA G A e).ncard / 2 ^ A.card * μ) • v = 0 := by
    rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · have : μ * (μ - (stabA G A e).ncard / 2 ^ A.card) = 0 := by rw [← h4]; ring
    rcases mul_eq_zero.1 this with h5 | h5
    · exact Or.inl h5
    · exact Or.inr (sub_eq_zero.1 h5)
  · exact absurd h4 hv

/-- **HDERVB06 Eq. (133)**, with `rank(𝒮_A) = log₂|𝒮_A|`. -/
theorem stabilizerRank_apply (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) {n : ℕ}
    (e : V ≃ Fin n) :
    (stabA G A e).ncard * (rhoA G A).rank = 2 ^ A.card ∧
      Nat.log 2 (rhoA G A).rank = A.card - Nat.log 2 (stabA G A e).ncard := by
  set F := (cutMat G A).mulVecLin
  set c : ℂ := ((2 : ℂ) ^ Fintype.card {b // b ∉ A})⁻¹ * (kerSet F).card
  have hc : c ≠ 0 := coef_ne_zero _ _ (kerSet_card_pos _)
  have hP := projSum_mul_self (inducedIn G A) (imSet F)
  -- `ρ² = c ρ` from the projection, and `ρ² = (|𝒮_A|/2^{|A|}) ρ` from Eq. (114)
  have hsq : rhoA G A * rhoA G A = c • rhoA G A := by
    rw [rhoA_eq_proj, smul_mul_smul_comm, hP, smul_smul]
  have hne : rhoA G A ≠ 0 := by
    intro h0
    have hr := rank_rhoA G A
    rw [h0, Matrix.rank_zero] at hr
    exact absurd hr.symm (pow_ne_zero _ two_ne_zero)
  have hκ : ((stabA G A e).ncard : ℂ) / 2 ^ A.card = c := by
    have h1 := (projectorForm_apply G A e).symm.trans hsq
    rw [← sub_eq_zero, ← sub_smul] at h1
    exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hne)
  have hkm := card_kerSet_mul F
  have hrank : (rhoA G A).rank = (imSet F).card := by
    rw [rhoA_eq_proj, rank_smul_proj _ _ hc]
  have hmul : (stabA G A e).ncard * (rhoA G A).rank = 2 ^ A.card := by
    rw [hrank]
    have h2 : ((stabA G A e).ncard : ℂ) * (imSet F).card = 2 ^ A.card := by
      have hm : ((kerSet F).card : ℂ) * (imSet F).card = 2 ^ Fintype.card {b // b ∉ A} := by
        exact_mod_cast hkm
      have hpos : ((2 : ℂ) ^ A.card) ≠ 0 := pow_ne_zero _ two_ne_zero
      have hposB : ((2 : ℂ) ^ Fintype.card {b // b ∉ A}) ≠ 0 := pow_ne_zero _ two_ne_zero
      rw [div_eq_iff hpos] at hκ
      rw [hκ]
      simp only [c]
      field_simp
      linear_combination hm
    exact_mod_cast h2
  refine ⟨hmul, ?_⟩
  -- `log₂`: the rank is `2^r` with `r ≤ |A|`, so `|𝒮_A| = 2^{|A| − r}`
  have hr := rank_rhoA G A
  have hle : (cutMat G A).rank ≤ A.card := by
    have := Matrix.rank_le_card_height (cutMat G A)
    simpa using this
  set r := (cutMat G A).rank
  have hS : (stabA G A e).ncard = 2 ^ (A.card - r) := by
    rw [hr, ← Nat.sub_add_cancel hle, pow_add] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num) r) hmul
  rw [hr, hS, Nat.log_pow (by norm_num), Nat.log_pow (by norm_num)]
  omega

end

end QCertBench.SCHMIDTGRAPH
