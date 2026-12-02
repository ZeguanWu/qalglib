import QCertBench.QSVT.Theorem17

/-!
# QSVT: Definition 16 does not depend on the decomposition

A local derivation (D2 in `ITEM.md`); the source does not address the point. `svEven` factors through
`Π` and acts on any eigenvector `ψ'_j` of `A†A` by `f(ς'_j)`, because two eigenvectors with different
values are orthogonal. `svOdd f` is `A` composed with `svEven (f / x)`.
-/

namespace QCertBench.QSVT

open scoped InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {Pi Pit A : E →L[ℂ] E} {d dt d' dt' : ℕ} {ς ς' : ℕ → ℝ} {ψ ψt ψ' ψt' : ℕ → E}

/-- `A†Aψ_i = ς_i²ψ_i`. -/
theorem IsSVD.gram (h : IsSVD Pi Pit A d dt ς ψ ψt) {i : ℕ} (hi : i < d) :
    star A (A (ψ i)) = ((ς i : ℂ) ^ 2) • ψ i := by
  rw [h.A_ψ hi, map_smul]
  by_cases hdt : i < dt
  · rw [h.Astar_ψt hdt, smul_smul, sq]
  · have h0 : ς i = 0 := h.zero_of_ge (min_le_of_right_le (not_lt.mp hdt))
    simp [h0]

/-- Two eigenvectors of `A†A` that are not orthogonal have the same value. -/
theorem overlap_eq (h : IsSVD Pi Pit A d dt ς ψ ψt) (h' : IsSVD Pi Pit A d' dt' ς' ψ' ψt') {i j : ℕ}
    (hi : i < d) (hj : j < d') (hne : ⟪ψ i, ψ' j⟫_ℂ ≠ 0) : ς i = ς' j := by
  have h1 : ⟪star A (A (ψ i)), ψ' j⟫_ℂ = ⟪ψ i, star A (A (ψ' j))⟫_ℂ := by
    rw [inner_star_left, inner_star_right]
  rw [h.gram hi, h'.gram hj, inner_smul_left, inner_smul_right, map_pow, Complex.conj_ofReal] at h1
  have h2 : (ς i : ℂ) ^ 2 = (ς' j : ℂ) ^ 2 := mul_right_cancel₀ hne h1
  have h3 : ς i ^ 2 = ς' j ^ 2 := by exact_mod_cast h2
  exact (sq_eq_sq₀ (h.nonneg i) (h'.nonneg j)).mp h3

/-- `svEven` on a vector of the other decomposition. -/
theorem svEven_ψ' (hP : IsStarProjection Pi) (h : IsSVD Pi Pit A d dt ς ψ ψt)
    (h' : IsSVD Pi Pit A d' dt' ς' ψ' ψt') (f : ℝ → ℂ) {j : ℕ} (hj : j < d') :
    svEven f d ς ψ (ψ' j) = f (ς' j) • ψ' j := by
  have hexp := h.pi_apply hP (ψ' j)
  rw [h'.fix hP hj] at hexp
  rw [svEven_apply]
  conv_rhs => rw [hexp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hne : ⟪ψ i, ψ' j⟫_ℂ = 0
  · simp [hne]
  · rw [overlap_eq h h' (Finset.mem_range.mp hi) hj hne]

/-- `svEven` depends only on `Πx`. -/
theorem svEven_pi (hP : IsStarProjection Pi) (h : IsSVD Pi Pit A d dt ς ψ ψt) (f : ℝ → ℂ) (x : E) :
    svEven f d ς ψ (Pi x) = svEven f d ς ψ x := by
  rw [svEven_apply, svEven_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← proj_inner hP, h.fix hP (Finset.mem_range.mp hi)]

/-- **Definition 16, even form, does not depend on the decomposition,** for every `f`. -/
theorem svEven_eq (hP : IsStarProjection Pi) (h : IsSVD Pi Pit A d dt ς ψ ψt)
    (h' : IsSVD Pi Pit A d' dt' ς' ψ' ψt') (f : ℝ → ℂ) :
    svEven f d ς ψ = svEven f d' ς' ψ' := by
  ext x
  rw [← svEven_pi hP h f x, h'.pi_apply hP x, map_sum, svEven_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_smul, svEven_ψ' hP h h' f (Finset.mem_range.mp hj), smul_comm]

/-- `svOdd f = A ∘ svEven (f / x)` for `f(0) = 0`. -/
theorem svOdd_eq_comp (h : IsSVD Pi Pit A d dt ς ψ ψt) {f : ℝ → ℂ} (h0 : f 0 = 0) :
    svOdd f d dt ς ψ ψt = A * svEven (fun x => f x / (x : ℂ)) d ς ψ := by
  ext x
  rw [svOdd_apply]
  show _ = A (svEven (fun x => f x / (x : ℂ)) d ς ψ x)
  rw [svEven_apply, map_sum]
  have hterm : ∀ i ∈ Finset.range d,
      A ((f (ς i) / (ς i : ℂ)) • ⟪ψ i, x⟫_ℂ • ψ i) = f (ς i) • ⟪ψ i, x⟫_ℂ • ψt i := by
    intro i hi
    rw [map_smul, map_smul, h.A_ψ (Finset.mem_range.mp hi)]
    by_cases hs : ς i = 0
    · simp [hs, h0]
    · have hc : (ς i : ℂ) ≠ 0 := by exact_mod_cast hs
      rw [smul_comm ⟪ψ i, x⟫_ℂ, smul_smul (f (ς i) / (ς i : ℂ)), div_mul_cancel₀ _ hc]
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_left _ _))
  · intro i _ hm
    have h1 : ς i = 0 := h.zero_of_ge (not_lt.mp fun hlt => hm (Finset.mem_range.mpr hlt))
    rw [h1]
    simp [h0]

/-- **Definition 16, odd form, does not depend on the decomposition.** -/
theorem svOdd_eq (hP : IsStarProjection Pi) (h : IsSVD Pi Pit A d dt ς ψ ψt)
    (h' : IsSVD Pi Pit A d' dt' ς' ψ' ψt') {f : ℝ → ℂ} (hf : ∀ x, f (-x) = -f x) :
    svOdd f d dt ς ψ ψt = svOdd f d' dt' ς' ψ' ψt' := by
  have h0 : f 0 = 0 := by
    have := hf 0
    rw [neg_zero] at this
    exact self_eq_neg.mp this
  rw [svOdd_eq_comp h h0, svOdd_eq_comp h' h0, svEven_eq hP h h']

/-- **Definition 16 does not depend on the decomposition.** -/
theorem wellDefined : WellDefined E :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP _ h h' =>
    ⟨fun hf => svOdd_eq hP h h' hf, fun _ => svEven_eq hP h h' _⟩

end

end QCertBench.QSVT
