import QCertBench.JORDAN.Basic

/-!
# JORDAN: one block inside an invariant subspace

GSLW (arXiv:1806.01838v1) Definition 12 and Lemma 14 at `U = I`, `Π = Q`, `Π̃ = P`, so
`A = PQ`, `AA† = PQP` and `A† = QP`. Inside a nonzero subspace `W` invariant under `P` and `Q`:
* if `P` is not zero on `W`, take a unit eigenvector `v` of `PQP` in `W ∩ img P` (GSLW's `|ψ̃_i⟩`);
  its eigenvalue is `‖Qv‖² = ς_i²`. If `0 < ‖Qv‖ < 1`, the block is `span{v, w}` with
  `w = Qv/‖Qv‖` (GSLW's `|ψ_i⟩ = A†|ψ̃_i⟩/ς_i`), on which `P = |v⟩⟨v|`, `Q = |w⟩⟨w|` and
  `⟨v|w⟩ = ‖Qv‖ = cos θ` (`isBlock_pair`). If `Qv = v` (`ς_i = 1`, GSLW's `H_i`, `i ∈ [k]`) or
  `Qv = 0` (GSLW's `H̃_i^L`), the block is the line through `v`;
* if `P` is zero on `W`, a unit eigenvector of `Q` in `W` spans a line (GSLW's `H_i^R`, and the
  lines of `H_⊥`).
-/

namespace QCertBench.JORDAN

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P Q : E →L[ℂ] E}

/-- **The two-dimensional block** `span{v, Qv/‖Qv‖}` (GSLW's `H_i`, `i ∈ [r] \ [k]`, at `U = I`):
for a unit `v` with `Pv = v`, `P(Qv) = ‖Qv‖² v` and `0 < ‖Qv‖ < 1`. -/
theorem isBlock_pair (hQ : IsStarProjection Q) {v : E}
    (hv1 : ‖v‖ = 1) (hPv : P v = v) (hPQv : P (Q v) = ((‖Q v‖ ^ 2 : ℝ) : ℂ) • v)
    (hm0 : 0 < ‖Q v‖) (hm1 : ‖Q v‖ < 1) :
    IsBlock P Q (Submodule.span ℂ {v, ((‖Q v‖ : ℂ))⁻¹ • Q v}) := by
  set m : ℝ := ‖Q v‖ with hm
  set w : E := ((m : ℂ))⁻¹ • Q v with hw
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hQv : Q v = (m : ℂ) • w := by
    rw [hw, smul_smul, mul_inv_cancel₀ hmC, one_smul]
  have hw1 : ‖w‖ = 1 := by
    rw [hw, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hm0.le, ← hm]
    exact inv_mul_cancel₀ hm0.ne'
  have hQw : Q w = w := by rw [hw, map_smul, proj_idem hQ]
  have hPw : P w = (m : ℂ) • v := by
    rw [hw, map_smul, hPQv, smul_smul]
    congr 1
    push_cast
    field_simp
  have hvv : ⟪v, v⟫_ℂ = 1 := inner_self_of_norm_one hv1
  have hww : ⟪w, w⟫_ℂ = 1 := inner_self_of_norm_one hw1
  have hvw : ⟪v, w⟫_ℂ = (m : ℂ) := by
    rw [hw, inner_smul_right, proj_inner_self hQ, ← hm]
    push_cast
    field_simp
  have hwv : ⟪w, v⟫_ℂ = (m : ℂ) := by
    rw [← inner_conj_symm, hvw, Complex.conj_ofReal]
  have hact : ∀ x ∈ Submodule.span ℂ {v, w}, P x = ⟪v, x⟫_ℂ • v ∧ Q x = ⟪w, x⟫_ℂ • w := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    simp only [map_add, map_smul, hPv, hPw, hQv, hQw, inner_add_right, inner_smul_right, hvv,
      hww, hvw, hwv]
    constructor <;> module
  have hvS : v ∈ Submodule.span ℂ {v, w} := Submodule.subset_span (by simp)
  have hwS : w ∈ Submodule.span ℂ {v, w} := Submodule.subset_span (by simp)
  have hli : LinearIndependent ℂ ![v, w] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg (fun z => ⟪v, z⟫_ℂ) hst
    have h2 := congrArg (fun z => ⟪w, z⟫_ℂ) hst
    simp only [inner_add_right, inner_smul_right, hvv, hww, hvw, hwv, inner_zero_right] at h1 h2
    have hm2 : (1 : ℂ) - (m : ℂ) ^ 2 ≠ 0 := by
      have : m ^ 2 < 1 := by nlinarith
      have : (1 : ℝ) - m ^ 2 ≠ 0 := by linarith
      exact_mod_cast this
    have hs : s = 0 := by
      have : s * (1 - (m : ℂ) ^ 2) = 0 := by linear_combination h1 - (m : ℂ) * h2
      exact (mul_eq_zero.mp this).resolve_right hm2
    refine ⟨hs, ?_⟩
    linear_combination h2 - (m : ℂ) * hs
  have hrange : Set.range ![v, w] = {v, w} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro (rfl | rfl) <;> simp
  have hdim : Module.finrank ℂ (Submodule.span ℂ {v, w}) = 2 := by
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨fun x hx => ?_, fun x hx => ?_, Or.inr ⟨hdim, Real.arccos m, ⟨?_, ?_⟩, ?_⟩⟩
  · rw [(hact x hx).1]
    exact Submodule.smul_mem _ _ hvS
  · rw [(hact x hx).2]
    exact Submodule.smul_mem _ _ hwS
  · exact Real.arccos_pos.mpr hm1
  · exact Real.arccos_lt_pi_div_two.mpr hm0
  · refine ⟨v, w, hvS, hwS, hv1, hw1, ?_, hact⟩
    rw [hvw, Real.cos_arccos (by linarith) hm1.le]

/-- **One block inside a nonzero invariant subspace** `W`. -/
theorem exists_block (hP : IsStarProjection P) (hQ : IsStarProjection Q) (W : Submodule ℂ E)
    (hW : W ≠ ⊥) (hPW : Invariant P W) (hQW : Invariant Q W) :
    ∃ S : Submodule ℂ E, S ≤ W ∧ S ≠ ⊥ ∧ IsBlock P Q S := by
  have line : ∀ v ∈ W, v ≠ 0 → P v ∈ ℂ ∙ v → Q v ∈ ℂ ∙ v →
      ∃ S : Submodule ℂ E, S ≤ W ∧ S ≠ ⊥ ∧ IsBlock P Q S := fun v hvW hv0 hPv hQv =>
    ⟨ℂ ∙ v, (Submodule.span_singleton_le_iff_mem _ _).mpr hvW,
      fun h => hv0 (Submodule.span_singleton_eq_bot.mp h), isBlock_line hv0 hPv hQv⟩
  by_cases hcase : ∀ x ∈ W, P x = 0
  · -- `P` vanishes on `W`: an eigenvector of `Q` spans a line.
    obtain ⟨v, hvW, hv1, μ, hQv⟩ :=
      exists_unit_eigenvector (Q : E →ₗ[ℂ] E) W hW (fun x hx => hQW x hx)
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv1
    refine line v hvW hv0 ?_ ?_
    · rw [hcase v hvW]
      exact Submodule.zero_mem _
    · exact Submodule.mem_span_singleton.mpr ⟨μ, hQv.symm⟩
  · push Not at hcase
    obtain ⟨x₀, hx₀W, hPx₀⟩ := hcase
    set U : Submodule ℂ E := W ⊓ LinearMap.range (P : E →ₗ[ℂ] E) with hUdef
    have hU : U ≠ ⊥ := by
      intro h
      have hmem : P x₀ ∈ U := ⟨hPW x₀ hx₀W, x₀, rfl⟩
      rw [h, Submodule.mem_bot] at hmem
      exact hPx₀ hmem
    set T : E →ₗ[ℂ] E := (P : E →ₗ[ℂ] E) ∘ₗ (Q : E →ₗ[ℂ] E) ∘ₗ (P : E →ₗ[ℂ] E) with hT
    have hTU : ∀ x ∈ U, T x ∈ U := fun x hx => ⟨hPW _ (hQW _ (hPW _ hx.1)), _, rfl⟩
    -- a unit eigenvector `v` of `PQP` in `W ∩ img P` (GSLW's `|ψ̃_i⟩`)
    obtain ⟨v, hvU, hv1, μ, hTv⟩ := exists_unit_eigenvector T U hU hTU
    have hPv : P v = v := proj_of_mem_range hP hvU.2
    have hvW : v ∈ W := hvU.1
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv1
    have hPQv' : P (Q v) = μ • v := by
      have h : T v = P (Q (P v)) := rfl
      rw [← hTv, h, hPv]
    -- its eigenvalue is `‖Qv‖²`
    have hμ : μ = ((‖Q v‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ⟪v, P (Q v)⟫_ℂ = μ := by
        rw [hPQv', inner_smul_right, inner_self_of_norm_one hv1, mul_one]
      have h2 : ⟪v, P (Q v)⟫_ℂ = ⟪v, Q v⟫_ℂ := by
        rw [← proj_inner hP, hPv]
      rw [← h1, h2, proj_inner_self hQ]
    have hPQv : P (Q v) = ((‖Q v‖ ^ 2 : ℝ) : ℂ) • v := by rw [hPQv', hμ]
    have hPv_mem : P v ∈ ℂ ∙ v := by rw [hPv]; exact Submodule.mem_span_singleton_self v
    by_cases hQ0 : Q v = 0
    · -- `Qv = 0`: the line through `v` (GSLW's `H̃_i^L`)
      refine line v hvW hv0 hPv_mem ?_
      rw [hQ0]
      exact Submodule.zero_mem _
    by_cases hQ1 : Q v = v
    · -- `Qv = v`: the line through `v` (GSLW's `H_i`, `i ∈ [k]`)
      refine line v hvW hv0 hPv_mem ?_
      rw [hQ1]
      exact Submodule.mem_span_singleton_self v
    -- `0 < ‖Qv‖ < 1`: the two-dimensional block
    have hm0 : 0 < ‖Q v‖ := norm_pos_iff.mpr hQ0
    have hm1 : ‖Q v‖ < 1 := by
      have hpy := proj_pythag hQ v
      have hd : 0 < ‖v - Q v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hQ1))
      rw [hv1] at hpy
      nlinarith [norm_nonneg (Q v)]
    refine ⟨_, ?_, ?_, isBlock_pair hQ hv1 hPv hPQv hm0 hm1⟩
    · rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hvW, W.smul_mem _ (hQW v hvW)⟩
    · intro h
      have hvS : v ∈ Submodule.span ℂ {v, ((‖Q v‖ : ℂ))⁻¹ • Q v} :=
        Submodule.subset_span (by simp)
      rw [h, Submodule.mem_bot] at hvS
      exact hv0 hvS

end QCertBench.JORDAN
