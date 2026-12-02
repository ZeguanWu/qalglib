import QCertBench.QSVT.Blocks
import QCertBench.QSVT.Exists

/-!
# QSVT: Lemma 14 for general `U`

GSLW Lemma 14 with Definition 12 and Table 2. Item `JORDAN` proved `U = I`. Every claim about the `H` side
is proved once, for the data `(U, Π, Π̃, d, d̃, ψ, ψ̃)`. The `H̃` side is the same claim for the swapped data
`(U†, Π̃, Π, d̃, d, ψ̃, ψ)`, which is again a singular value decomposition (`IsSVD.swap`). This is the print's
"by symmetry".
-/

namespace QCertBench.QSVT

open scoped InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {U Pi Pit : E →L[ℂ] E} {d dt : ℕ} {ς : ℕ → ℝ} {ψ ψt : ℕ → E}

/-! ### The swap -/

/-- **The symmetry of Definition 11**: `(U†, Π̃, Π)` has the swapped decomposition. -/
theorem IsSVD.swap (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) (hP : IsStarProjection Pi)
    (hPt : IsStarProjection Pit) : IsSVD Pit Pi (Pi * star U * Pit) dt d ς ψt ψ := by
  refine ⟨h.orthT, h.2.2.2.1, h.orth, h.2.1, h.nonneg, h.anti, ?_, ?_⟩
  · intro i hi
    exact h.zero_of_ge (by rwa [min_comm])
  · have hs : Pi * star U * Pit = star (Pit * U * Pi) := by
      rw [star_mul, star_mul, hP.isSelfAdjoint.star_eq, hPt.isSelfAdjoint.star_eq, mul_assoc]
    rw [hs, min_comm]
    ext x
    refine ext_inner_right ℂ fun y => ?_
    rw [inner_star_left, h.A_apply, _root_.sum_apply, inner_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_apply, InnerProductSpace.rankOne_apply, inner_smul_right, inner_smul_left,
      Complex.conj_ofReal, inner_conj_symm]
    ring

theorem psiPerp_swap (i : ℕ) : psiPerp (star U) Pit ς ψ i = psitPerp U Pit ς ψ i := by
  simp [psiPerp, psitPerp]

theorem psitPerp_swap (i : ℕ) : psitPerp (star U) Pi ς ψt i = psiPerp U Pi ς ψt i := rfl

theorem spanH_swap (k r : ℕ) :
    spanH (star U) Pit dt d k r ς ψt ψ = spanHt U Pit d dt k r ς ψ ψt := by
  ext v
  simp only [spanH, spanHt, Set.mem_ofPred_eq, psiPerp_swap, star_star]

theorem spanHt_swap (k r : ℕ) :
    spanHt (star U) Pi dt d k r ς ψt ψ = spanH U Pi d dt k r ς ψ ψt := by
  ext v
  simp only [spanH, spanHt, Set.mem_ofPred_eq, psitPerp_swap]

theorem Hperp_swap (k r : ℕ) :
    Hperp (star U) Pit dt d k r ς ψt ψ = HtPerp U Pit d dt k r ς ψ ψt := by
  rw [Hperp, HtPerp, spanH_swap]

/-! ### The cuts -/

theorem topCount_eq (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) (hU : U ∈ unitary (E →L[ℂ] E))
    (hP : IsStarProjection Pi) (hPt : IsStarProjection Pit) {k' : ℕ} (hk' : k' ≤ min d dt)
    (h1 : ∀ i < k', ς i = 1) (h2 : ς k' ≠ 1) : topCount d dt ς = k' := by
  classical
  have hfil : ((Finset.range (min d dt)).filter fun i => ς i = 1) = Finset.range k' := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hi⟩
      by_contra hn
      have hle : ς i ≤ ς k' := h.anti (not_lt.mp hn)
      have hlt : ς k' < 1 := lt_of_le_of_ne (sv_le_one hU hP hPt h k') h2
      linarith
    · intro hi
      exact ⟨lt_of_lt_of_le hi hk', h1 i hi⟩
  unfold topCount
  convert Finset.card_range k'

theorem rankOf_eq (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) {r' : ℕ} (hr' : r' ≤ min d dt)
    (hpos : ∀ i < r', 0 < ς i) (hzero : ∀ i, r' ≤ i → ς i = 0) :
    rankOf (Pit * U * Pi) = r' := by
  have hrdt : r' ≤ dt := hr'.trans (min_le_right _ _)
  have hrd : r' ≤ d := hr'.trans (min_le_left _ _)
  have hor : Orthonormal ℂ (fun i : Fin r' => ψt i) :=
    h.orthT.comp (Fin.castLE hrdt) (Fin.castLE_injective hrdt)
  have hrange : LinearMap.range ((Pit * U * Pi : E →L[ℂ] E) : E →ₗ[ℂ] E) =
      Submodule.span ℂ (Set.range fun i : Fin r' => ψt i) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      show (Pit * U * Pi) x ∈ _
      rw [h.A_apply]
      refine Submodule.sum_mem _ fun i hi => ?_
      by_cases hir : i < r'
      · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨i, hir⟩, rfl⟩))
      · rw [hzero i (not_lt.mp hir)]
        simp
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      have hc : (ς i : ℂ) ≠ 0 := by exact_mod_cast (hpos i i.2).ne'
      refine ⟨((ς i : ℂ)⁻¹) • ψ i, ?_⟩
      show (Pit * U * Pi) (((ς i : ℂ)⁻¹) • ψ i) = _
      rw [map_smul, h.A_ψ (lt_of_lt_of_le i.2 hrd), smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [rankOf, hrange, finrank_span_eq_card hor.linearIndependent, Fintype.card_fin]

/-- **The cuts of Definition 12**, for a projected unitary. -/
theorem cuts (hU : U ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi) (hPt : IsStarProjection Pit)
    (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) :
    Cuts d dt (topCount d dt ς) (rankOf (Pit * U * Pi)) ς := by
  classical
  have hm : ς (min d dt) = 0 := h.zero_of_ge le_rfl
  obtain ⟨r', hr', hrpos, hrzero⟩ := exists_cut h.anti h.nonneg hm
  have hex : ∃ i, ς i ≠ 1 := ⟨min d dt, by rw [hm]; norm_num⟩
  have hk1 : ∀ i < Nat.find hex, ς i = 1 := fun i hi => not_not.mp (Nat.find_min hex hi)
  have hk2 : ς (Nat.find hex) ≠ 1 := Nat.find_spec hex
  have hkm : Nat.find hex ≤ min d dt := Nat.find_min' hex (by rw [hm]; norm_num)
  have hk := topCount_eq h hU hP hPt hkm hk1 hk2
  have hr := rankOf_eq h hr' hrpos hrzero
  rw [hk, hr]
  have hkr : Nat.find hex ≤ r' := by
    by_contra hn
    have := hk1 r' (not_le.mp hn)
    rw [hrzero r' le_rfl] at this
    norm_num at this
  refine ⟨hkr, hr', hk1, fun i hki hir => ⟨hrpos i hir, ?_⟩, hrzero⟩
  have hle : ς i ≤ ς (Nat.find hex) := h.anti hki
  have hlt : ς (Nat.find hex) < 1 := lt_of_le_of_ne (sv_le_one hU hP hPt h _) hk2
  linarith

variable (hU : U ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi) (hPt : IsStarProjection Pit)
  (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) {k r : ℕ} (hc : Cuts d dt k r ς)

include hU hP hPt h hc

/-! ### Table 2, the `H` side -/

/-- `⟨(I−Π)U†ψ̃_i|U†ψ̃_j⟩ = δ_{ij}(1 − ς_i²)`, the calculation of (21), (22). -/
theorem inner_compl_v {i j : ℕ} (hid : i < d) (hidt : i < dt) (hjdt : j < dt) :
    ⟪(1 - Pi) (star U (ψt i)), star U (ψt j)⟫_ℂ =
      if i = j then 1 - (ς i : ℂ) ^ 2 else 0 := by
  have h1 : ⟪star U (ψt i), star U (ψt j)⟫_ℂ = if i = j then 1 else 0 := by
    rw [inner_U_U (star_mem_unitary hU), h.inner_ψt hidt hjdt]
  have h2 : ⟪Pi (star U (ψt i)), star U (ψt j)⟫_ℂ =
      ⟪Pi (star U (ψt i)), Pi (star U (ψt j))⟫_ℂ := by
    conv_rhs => rw [proj_inner hP, proj_proj hP]
    exact proj_inner hP _ _
  have h3 : ⟪ψ i, (ς j : ℂ) • ψ j⟫_ℂ = if i = j then (ς i : ℂ) else 0 := by
    by_cases hjd : j < d
    · rw [inner_smul_right, h.inner_ψ hid hjd]
      split_ifs with he
      · simp [he]
      · simp
    · have h0 : ς j = 0 := h.zero_of_ge (min_le_of_left_le (not_lt.mp hjd))
      have hne : i ≠ j := fun e => hjd (e ▸ hid)
      simp [h0, hne]
  have hsub : (1 - Pi) (star U (ψt i)) = star U (ψt i) - Pi (star U (ψt i)) := by simp
  rw [hsub, inner_sub_left, h1, h2, pi_Ustar_ψt h hP hPt hidt, pi_Ustar_ψt h hP hPt hjdt,
    inner_smul_left, h3, Complex.conj_ofReal]
  split_ifs <;> ring

theorem inner_compl_compl_proj (x y : E) : ⟪(1 - Pi) x, Pi y⟫_ℂ = 0 := by
  rw [← proj_inner hP, proj_compl_proj hP, inner_zero_left]

theorem table19 {i j : ℕ} (hi : i < d) (_ : k ≤ j) (_ : j < r) :
    ⟪ψ i, psiPerp U Pi ς ψt j⟫_ℂ = 0 := by
  have hfx : ⟪ψ i, (1 - Pi) (star U (ψt j))⟫_ℂ = 0 := by
    conv_lhs => rw [← h.fix hP hi]
    exact inner_proj_compl hP _ _
  rw [psiPerp, inner_smul_right, hfx, mul_zero]

theorem table20 {i j : ℕ} (hi : i < d) (hrj : r ≤ j) (hj : j < dt) :
    ⟪ψ i, star U (ψt j)⟫_ℂ = 0 := by
  have h0 : ς j = 0 := hc.2.2.2.2 j hrj
  conv_lhs => rw [← h.fix hP hi]
  rw [proj_inner hP, pi_Ustar_ψt h hP hPt hj, h0]
  simp

theorem inner_perp_v {i j : ℕ} (_ : k ≤ i) (hir : i < r) (hj : j < dt) :
    ⟪psiPerp U Pi ς ψt i, star U (ψt j)⟫_ℂ =
      ((√(1 - ς i ^ 2) : ℝ) : ℂ)⁻¹ * if i = j then 1 - (ς i : ℂ) ^ 2 else 0 := by
  have hid : i < d := lt_of_lt_of_le hir (hc.2.1.trans (min_le_left _ _))
  have hidt : i < dt := lt_of_lt_of_le hir (hc.2.1.trans (min_le_right _ _))
  rw [psiPerp, inner_smul_left, inner_compl_v hU hP hPt h hc hid hidt hj, map_inv₀,
    Complex.conj_ofReal]

theorem table21 {i j : ℕ} (hki : k ≤ i) (hir : i < r) (hkj : k ≤ j) (hjr : j < r) :
    ⟪psiPerp U Pi ς ψt i, psiPerp U Pi ς ψt j⟫_ℂ = if i = j then 1 else 0 := by
  have hjdt : j < dt := lt_of_lt_of_le hjr (hc.2.1.trans (min_le_right _ _))
  have hsj : (1 - Pi) (star U (ψt j)) = star U (ψt j) - Pi (star U (ψt j)) := by simp
  have hperp : ⟪psiPerp U Pi ς ψt i, Pi (star U (ψt j))⟫_ℂ = 0 := by
    rw [psiPerp, inner_smul_left, inner_compl_compl_proj hU hP hPt h hc, mul_zero]
  have h1 : ⟪psiPerp U Pi ς ψt i, (1 - Pi) (star U (ψt j))⟫_ℂ =
      ⟪psiPerp U Pi ς ψt i, star U (ψt j)⟫_ℂ := by
    rw [hsj, inner_sub_right, hperp, sub_zero]
  conv_lhs => rw [psiPerp.eq_def U Pi ς ψt j]
  rw [inner_smul_right, h1, inner_perp_v hU hP hPt h hc hki hir hjdt]
  split_ifs with he
  · subst he
    obtain ⟨h0, h1'⟩ := hc.2.2.2.1 i hki hir
    have hs : ((√(1 - ς i ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sqrt_ne_zero h0.le h1'
    have hss : ((√(1 - ς i ^ 2) : ℝ) : ℂ) * ((√(1 - ς i ^ 2) : ℝ) : ℂ) = 1 - (ς i : ℂ) ^ 2 := by
      have := sqrt_mul_self_eq h0.le h1'.le
      exact_mod_cast this
    rw [← hss]
    field_simp
  · simp

theorem table22 {i j : ℕ} (hki : k ≤ i) (hir : i < r) (hrj : r ≤ j) (hj : j < dt) :
    ⟪psiPerp U Pi ς ψt i, star U (ψt j)⟫_ℂ = 0 := by
  rw [inner_perp_v hU hP hPt h hc hki hir hj, ite_eq_right (by omega), mul_zero]

theorem table23 {i j : ℕ} (hi : i < dt) (hj : j < dt) :
    ⟪star U (ψt i), star U (ψt j)⟫_ℂ = if i = j then 1 else 0 := by
  rw [inner_U_U (star_mem_unitary hU), h.inner_ψt hi hj]

/-! ### The blocks, the `H` side -/

theorem U_ψ_top {i : ℕ} (hik : i < k) : U (ψ i) = (ς i : ℂ) • ψt i := by
  have hkr := hc.1
  have hid : i < d := lt_of_lt_of_le (lt_of_lt_of_le hik hkr) (hc.2.1.trans (min_le_left _ _))
  have hz : (1 - Pit) (U (ψ i)) = 0 := by
    have := norm_sq_compl_U hU hP hPt h hid
    rw [hc.2.2.1 i hik] at this
    have h2 : ‖(1 - Pit) (U (ψ i))‖ ^ 2 = 0 := by linarith
    simpa using h2
  have := U_ψ_split h hP hid
  rwa [hz, add_zero] at this

theorem U_ψ_block {i : ℕ} (hki : k ≤ i) (hir : i < r) :
    U (ψ i) = (ς i : ℂ) • ψt i + ((√(1 - ς i ^ 2) : ℝ) : ℂ) • psitPerp U Pit ς ψ i := by
  have hid : i < d := lt_of_lt_of_le hir (hc.2.1.trans (min_le_left _ _))
  obtain ⟨h0, h1⟩ := hc.2.2.2.1 i hki hir
  rw [smul_psitPerp h0.le h1]
  exact U_ψ_split h hP hid

theorem U_perp_block {i : ℕ} (hki : k ≤ i) (hir : i < r) :
    U (psiPerp U Pi ς ψt i) =
      ((√(1 - ς i ^ 2) : ℝ) : ℂ) • ψt i - (ς i : ℂ) • psitPerp U Pit ς ψ i := by
  have hid : i < d := lt_of_lt_of_le hir (hc.2.1.trans (min_le_left _ _))
  have hidt : i < dt := lt_of_lt_of_le hir (hc.2.1.trans (min_le_right _ _))
  exact U_psiPerp hU hP hPt h hid hidt (hc.2.2.2.1 i hki hir).2

/-- `U` maps the span of the `H` side into the span of the `H̃` side. -/
theorem map_span_le :
    (Submodule.span ℂ (spanH U Pi d dt k r ς ψ ψt)).map (U : E →ₗ[ℂ] E) ≤
      Submodule.span ℂ (spanHt U Pit d dt k r ς ψ ψt) := by
  have hkr := hc.1
  have hrd : r ≤ d := hc.2.1.trans (min_le_left _ _)
  have hrdt : r ≤ dt := hc.2.1.trans (min_le_right _ _)
  have hψt : ∀ i < dt, ψt i ∈ Submodule.span ℂ (spanHt U Pit d dt k r ς ψ ψt) := fun i hi =>
    Submodule.subset_span (Or.inl ⟨i, hi, rfl⟩)
  have hperp : ∀ i, k ≤ i → i < r →
      psitPerp U Pit ς ψ i ∈ Submodule.span ℂ (spanHt U Pit d dt k r ς ψ ψt) := fun i hk hr =>
    Submodule.subset_span (Or.inr (Or.inl ⟨i, hk, hr, rfl⟩))
  refine (Submodule.map_span_le _ _ _).mpr ?_
  rintro v (⟨i, hi, rfl⟩ | ⟨i, hki, hir, rfl⟩ | ⟨i, hri, hi, rfl⟩)
  · show U (ψ i) ∈ _
    by_cases hik : i < k
    · rw [U_ψ_top hU hP hPt h hc hik]
      exact Submodule.smul_mem _ _ (hψt i (by omega))
    · by_cases hir : i < r
      · rw [U_ψ_block hU hP hPt h hc (not_lt.mp hik) hir]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hψt i (by omega)))
          (Submodule.smul_mem _ _ (hperp i (not_lt.mp hik) hir))
      · exact Submodule.subset_span (Or.inr (Or.inr ⟨i, not_lt.mp hir, hi, rfl⟩))
  · show U (psiPerp U Pi ς ψt i) ∈ _
    rw [U_perp_block hU hP hPt h hc hki hir]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hψt i (by omega)))
      (Submodule.smul_mem _ _ (hperp i hki hir))
  · show U (star U (ψt i)) ∈ _
    rw [U_star_U hU]
    exact hψt i hi

/-! ### The projectors, the `H` side -/

theorem pi_perp (i : ℕ) : Pi (psiPerp U Pi ς ψt i) = 0 := by
  rw [psiPerp, map_smul, proj_compl_proj hP, smul_zero]

theorem pi_L {i : ℕ} (hri : r ≤ i) (hi : i < dt) : Pi (star U (ψt i)) = 0 := by
  rw [pi_Ustar_ψt h hP hPt hi, hc.2.2.2.2 i hri]
  simp

theorem pi_Hperp {x : E} (hx : x ∈ Hperp U Pi d dt k r ς ψ ψt) : Pi x = 0 := by
  rw [h.pi_apply hP x]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hm : ψ i ∈ Submodule.span ℂ (spanH U Pi d dt k r ς ψ ψt) :=
    Submodule.subset_span (Or.inl ⟨i, Finset.mem_range.mp hi, rfl⟩)
  rw [(Submodule.mem_orthogonal _ _).mp hx _ hm, zero_smul]

omit hU hP hPt h hc

/-! ### Both sides -/

theorem Cuts.swap (hc : Cuts d dt k r ς) : Cuts dt d k r ς := by
  obtain ⟨a, b, c, e, f⟩ := hc
  exact ⟨a, by rwa [min_comm], c, e, f⟩

/-- `U` maps `H_⊥` onto `H̃_⊥`. -/
theorem map_Hperp (hU : U ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi)
    (hPt : IsStarProjection Pit) (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt)
    (hc : Cuts d dt k r ς) :
    (Hperp U Pi d dt k r ς ψ ψt).map (U : E →ₗ[ℂ] E) = HtPerp U Pit d dt k r ς ψ ψt := by
  have hsw := h.swap hP hPt
  have hle := map_span_le hU hP hPt h hc
  have hle' := map_span_le (star_mem_unitary hU) hPt hP hsw hc.swap
  rw [spanH_swap, spanHt_swap] at hle'
  ext y
  simp only [Submodule.mem_map, Hperp, HtPerp, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨z, hz, rfl⟩ u hu
    have hu' : star U u ∈ Submodule.span ℂ (spanH U Pi d dt k r ς ψ ψt) :=
      hle' ⟨u, hu, rfl⟩
    have := hz _ hu'
    rw [inner_star_left] at this
    exact this
  · intro hy
    refine ⟨star U y, fun u hu => ?_, U_star_U hU y⟩
    rw [inner_star_right]
    exact hy _ (hle ⟨u, hu, rfl⟩)

/-- **GSLW Lemma 14.** -/
theorem lemma14 : Lemma14 E := by
  intro U Pi Pit d dt ς ψ ψt hU hP hPt h k r
  have hc : Cuts d dt k r ς := cuts hU hP hPt h
  have hsw := h.swap hP hPt
  have hU' := star_mem_unitary hU
  have hc' := hc.swap
  have hrd : r ≤ d := hc.2.1.trans (min_le_left _ _)
  have hrdt : r ≤ dt := hc.2.1.trans (min_le_right _ _)
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · -- the norm in Definition 12
    intro i hki hir
    have h1 := norm_sq_compl_Ustar hU hP hPt h (lt_of_lt_of_le hir hrdt)
    have h2 := norm_sq_compl_U hU hP hPt h (lt_of_lt_of_le hir hrd)
    exact ⟨by rw [← h1, Real.sqrt_sq (norm_nonneg _)], by rw [← h2, Real.sqrt_sq (norm_nonneg _)]⟩
  · -- Table 2
    refine ⟨fun i j hi hk hr => table19 hU hP hPt h hc hi hk hr,
      fun i j hi hr hj => table20 hU hP hPt h hc hi hr hj,
      fun i j hk hr hk' hr' => table21 hU hP hPt h hc hk hr hk' hr',
      fun i j hk hr hr' hj => table22 hU hP hPt h hc hk hr hr' hj,
      fun i j hi hj => table23 hU hP hPt h hc hi hj,
      fun i j hi hk hr => ?_, fun i j hi hr hj => ?_, fun i j hk hr hk' hr' => ?_,
      fun i j hk hr hr' hj => ?_, fun i j hi hj => ?_⟩
    · have := table19 hU' hPt hP hsw hc' hi hk hr
      rwa [psiPerp_swap] at this
    · have := table20 hU' hPt hP hsw hc' hi hr hj
      rwa [star_star] at this
    · have := table21 hU' hPt hP hsw hc' hk hr hk' hr'
      rwa [psiPerp_swap, psiPerp_swap] at this
    · have := table22 hU' hPt hP hsw hc' hk hr hr' hj
      rwa [psiPerp_swap, star_star] at this
    · have := table23 hU' hPt hP hsw hc' hi hj
      rwa [star_star] at this
  · -- the blocks of `U`
    exact ⟨fun i hi => U_ψ_top hU hP hPt h hc hi,
      fun i hk hr => ⟨U_ψ_block hU hP hPt h hc hk hr, U_perp_block hU hP hPt h hc hk hr⟩,
      fun i _ _ => U_star_U hU _, map_Hperp hU hP hPt h hc⟩
  · -- the projectors
    refine ⟨fun i hi => h.fix hP hi, fun i _ _ => pi_perp hU hP hPt h hc i,
      fun i hr hi => pi_L hU hP hPt h hc hr hi, fun x hx => pi_Hperp hU hP hPt h hc hx,
      fun i hi => h.fixT hPt hi, fun i _ _ => ?_, fun i hr hi => ?_, fun x hx => ?_⟩
    · have := pi_perp hU' hPt hP hsw hc' i
      rwa [psiPerp_swap] at this
    · have := pi_L hU' hPt hP hsw hc' hr hi
      rwa [star_star] at this
    · rw [← Hperp_swap] at hx
      exact pi_Hperp hU' hPt hP hsw hc' hx

end

end QCertBench.QSVT
