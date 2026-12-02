import QCertBench.JORDAN.Basic

/-!
# JORDAN: what a block gives (lemmas for later items)

Not part of the statement. These lemmas read off the blocks of a Jordan decomposition, for
`jordanrot` (item 30, the product of two reflections block by block) and the qubitization line.
* `oneDim_cases`: on a one-dimensional block, a star projection is the identity or zero (so each
  of `P`, `Q` is `1` or `0` there: NWZ09's four kinds of one-dimensional subspaces, Eq. (31),
  reading choice R7).
* `angle_apply`: on a two-dimensional block with lines `v`, `w` at angle `θ`: `Pv = v`, `Qw = w`,
  `Pw = cos θ v`, `Qv = cos θ w`; and `pqp_eigen`: `v` is an eigenvector of `PQP` with eigenvalue
  `cos² θ` (the link of R6 (c) to the eigenvalues of `PQP`).
* `angle_basis`: for `θ ∈ (0, π/2)`, the unit vector `v⊥ = (w − cos θ v)/sin θ` lies in the block,
  is orthogonal to `v`, is killed by `P`, and `w = cos θ v + sin θ v⊥`; when the block is
  two-dimensional, `v, v⊥` span it (`angle_span`). This is the form of ROT2's `Rotation`
  hypotheses (a unit vector in a subspace, a unit vector in its complement, and
  `sin θ g + cos θ b`).
-/

namespace QCertBench.JORDAN

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- On a one-dimensional subspace invariant under a star projection `P`, `P` is the identity or
zero. -/
theorem oneDim_cases [CompleteSpace E] {P : E →L[ℂ] E} (hP : IsStarProjection P)
    {V : Submodule ℂ E} (hV : Module.finrank ℂ V = 1) (hPV : Invariant P V) :
    (∀ x ∈ V, P x = x) ∨ (∀ x ∈ V, P x = 0) := by
  obtain ⟨⟨v, hvV⟩, hv0, hspan⟩ := finrank_eq_one_iff'.mp hV
  have hv0' : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  have gen : ∀ x ∈ V, ∃ d : ℂ, x = d • v := by
    intro x hx
    obtain ⟨d, hd⟩ := hspan ⟨x, hx⟩
    exact ⟨d, (congrArg Subtype.val hd).symm⟩
  obtain ⟨c, hc⟩ := gen (P v) (hPV v hvV)
  have hcc : c * c = c := by
    have h := proj_idem hP v
    rw [hc, map_smul, hc, smul_smul] at h
    exact smul_left_injective ℂ hv0' h
  have hc01 : c = 1 ∨ c = 0 := by
    rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hcc) with h | h
    · exact Or.inr h
    · exact Or.inl (sub_eq_zero.mp h)
  rcases hc01 with h1 | h0
  · left
    intro x hx
    obtain ⟨d, rfl⟩ := gen x hx
    rw [map_smul, hc, h1, one_smul]
  · right
    intro x hx
    obtain ⟨d, rfl⟩ := gen x hx
    rw [map_smul, hc, h0, zero_smul, smul_zero]

section Angle

variable {P Q : E →L[ℂ] E} {V : Submodule ℂ E} {θ : ℝ} {v w : E}

/-- The action of `P` and `Q` on the two lines of an angle block. -/
theorem angle_apply (hv : v ∈ V) (hw : w ∈ V) (hv1 : ‖v‖ = 1) (hw1 : ‖w‖ = 1)
    (hvw : ⟪v, w⟫_ℂ = (Real.cos θ : ℂ))
    (hact : ∀ x ∈ V, P x = ⟪v, x⟫_ℂ • v ∧ Q x = ⟪w, x⟫_ℂ • w) :
    P v = v ∧ Q w = w ∧ P w = (Real.cos θ : ℂ) • v ∧ Q v = (Real.cos θ : ℂ) • w := by
  have hwv : ⟪w, v⟫_ℂ = (Real.cos θ : ℂ) := by
    rw [← inner_conj_symm, hvw, Complex.conj_ofReal]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(hact v hv).1, inner_self_of_norm_one hv1, one_smul]
  · rw [(hact w hw).2, inner_self_of_norm_one hw1, one_smul]
  · rw [(hact w hw).1, hvw]
  · rw [(hact v hv).2, hwv]

/-- `v` is an eigenvector of `PQP` with eigenvalue `cos² θ`. -/
theorem pqp_eigen (hv : v ∈ V) (hw : w ∈ V) (hv1 : ‖v‖ = 1) (hw1 : ‖w‖ = 1)
    (hvw : ⟪v, w⟫_ℂ = (Real.cos θ : ℂ))
    (hact : ∀ x ∈ V, P x = ⟪v, x⟫_ℂ • v ∧ Q x = ⟪w, x⟫_ℂ • w) :
    P (Q (P v)) = ((Real.cos θ ^ 2 : ℝ) : ℂ) • v := by
  obtain ⟨hPv, -, hPw, hQv⟩ := angle_apply hv hw hv1 hw1 hvw hact
  rw [hPv, hQv, map_smul, hPw, smul_smul]
  push_cast
  ring_nf

/-- The unit vector `v⊥ = (w − cos θ v)/sin θ` of an angle block, for `θ ∈ (0, π/2)`: it lies in
the block, is orthogonal to `v`, is killed by `P`, and `w = cos θ v + sin θ v⊥`. -/
theorem angle_basis (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (hv : v ∈ V) (hw : w ∈ V)
    (hv1 : ‖v‖ = 1) (hw1 : ‖w‖ = 1) (hvw : ⟪v, w⟫_ℂ = (Real.cos θ : ℂ))
    (hact : ∀ x ∈ V, P x = ⟪v, x⟫_ℂ • v ∧ Q x = ⟪w, x⟫_ℂ • w) :
    ∃ u : E, u ∈ V ∧ ‖u‖ = 1 ∧ ⟪v, u⟫_ℂ = 0 ∧ P u = 0 ∧
      w = (Real.cos θ : ℂ) • v + (Real.sin θ : ℂ) • u := by
  have hs : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (Real.cos θ : ℂ) := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℂ, s = (Real.sin θ : ℂ) := ⟨_, rfl⟩
  rw [← hc] at hvw
  rw [← hc, ← hsdef]
  have hsC : s ≠ 0 := by rw [hsdef]; exact_mod_cast hs.ne'
  have hconj : (starRingEnd ℂ) c = c := by rw [hc]; exact Complex.conj_ofReal _
  have hsconj : (starRingEnd ℂ) s = s := by rw [hsdef]; exact Complex.conj_ofReal _
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    rw [hc, hsdef]
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hwv : ⟪w, v⟫_ℂ = c := by rw [← inner_conj_symm, hvw, hconj]
  have hvv := inner_self_of_norm_one hv1
  have hww := inner_self_of_norm_one hw1
  obtain ⟨t, ht⟩ : ∃ t : E, t = w - c • v := ⟨_, rfl⟩
  have hvt : ⟪v, t⟫_ℂ = 0 := by
    rw [ht, inner_sub_right, inner_smul_right, hvw, hvv]
    ring
  have htt : ⟪t, t⟫_ℂ = 1 - c ^ 2 := by
    calc ⟪t, t⟫_ℂ = ⟪w, t⟫_ℂ - (starRingEnd ℂ) c * ⟪v, t⟫_ℂ := by
          rw [ht, inner_sub_left, inner_smul_left]
      _ = ⟪w, t⟫_ℂ := by rw [hvt, mul_zero, sub_zero]
      _ = 1 - c ^ 2 := by
          rw [ht, inner_sub_right, inner_smul_right, hww, hwv]
          ring
  obtain ⟨u, hu⟩ : ∃ u : E, u = s⁻¹ • t := ⟨_, rfl⟩
  have hvu : ⟪v, u⟫_ℂ = 0 := by rw [hu, inner_smul_right, hvt, mul_zero]
  have huu : ⟪u, u⟫_ℂ = 1 := by
    rw [hu, inner_smul_left, inner_smul_right, htt, map_inv₀, hsconj,
      show (1 : ℂ) - c ^ 2 = s ^ 2 by linear_combination (-1 : ℂ) * hcs]
    field_simp
  have hu1 : ‖u‖ = 1 := by
    have h' : ‖u‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), huu]
      simp
    nlinarith [norm_nonneg u]
  have huV : u ∈ V := by
    rw [hu, ht]
    exact V.smul_mem _ (V.sub_mem hw (V.smul_mem _ hv))
  refine ⟨u, huV, hu1, hvu, ?_, ?_⟩
  · rw [(hact u huV).1, hvu, zero_smul]
  · rw [hu, ht, smul_smul, mul_inv_cancel₀ hsC, one_smul, add_sub_cancel]

/-- When the angle block is two-dimensional, `v` and `v⊥` span it. -/
theorem angle_span [FiniteDimensional ℂ E] (hV : Module.finrank ℂ V = 2) {u : E} (hv : v ∈ V)
    (hu : u ∈ V) (hv1 : ‖v‖ = 1) (hu1 : ‖u‖ = 1) (hvu : ⟪v, u⟫_ℂ = 0) :
    Submodule.span ℂ {v, u} = V := by
  have huv : ⟪u, v⟫_ℂ = 0 := by rw [← inner_conj_symm, hvu, map_zero]
  have hon : Orthonormal ℂ ![v, u] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hv1, hu1, hvu, huv]
  have hrange : Set.range ![v, u] = {v, u} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro (rfl | rfl) <;> simp
  have hle : Submodule.span ℂ {v, u} ≤ V := by
    rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hv, hu⟩
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [hV, ← hrange, finrank_span_eq_card hon.linearIndependent, Fintype.card_fin]

end Angle

end QCertBench.JORDAN
