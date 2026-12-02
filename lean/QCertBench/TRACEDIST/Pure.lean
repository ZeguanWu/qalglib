import QCertBench.TRACEDIST.Basic

/-!
# TRACEDIST: the trace distance of pure states

The proof of the claim `PureStates` of `QCertBench.TRACEDIST.Statement`, by TQI's route for
(1.184): "considering the spectrum of `αuu* − βvv*`; this operator is Hermitian, and has at most
two nonzero eigenvalues". The two nonzero eigenvalues `a, b` are fixed by `a + b = Tr X = α − β`
and `a² + b² = Tr X² = α² + β² − 2αβ|⟨u, v⟩|²` (`abs_add_abs_of_card_le_two`); they are the roots
(1.185).
-/

namespace QCertBench.TRACEDIST

open Matrix QCertBench.DENSITY
open scoped ComplexOrder InnerProductSpace

noncomputable section

/-- If at most two values of `f` are nonzero, `∑ f = s`, `∑ f² = q` and `s² ≤ q`, then
`∑ |f| = √(2q − s²)`: the two nonzero values `a, b` have `ab = (s² − q)/2 ≤ 0`, so
`|a| + |b| = |a − b|`. -/
lemma abs_add_abs_of_card_le_two {κ : Type*} [Fintype κ] (f : κ → ℝ)
    (hcard : Fintype.card {j // f j ≠ 0} ≤ 2) {s q : ℝ} (hs : ∑ j, f j = s)
    (hq : ∑ j, f j ^ 2 = q) (hsq : s ^ 2 ≤ q) : ∑ j, |f j| = √(2 * q - s ^ 2) := by
  classical
  set S := Finset.univ.filter fun j => f j ≠ 0
  have hS : S.card ≤ 2 := by rwa [Fintype.card_subtype] at hcard
  have hsum : ∀ g : ℝ → ℝ, g 0 = 0 → ∑ j, g (f j) = ∑ j ∈ S, g (f j) := by
    intro g hg
    refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_).symm
    have : f j = 0 := by simpa [S] using hj
    rw [this, hg]
  rw [hsum _ abs_zero]
  rw [hsum (fun x => x) rfl] at hs
  rw [hsum (fun x => x ^ 2) (by norm_num)] at hq
  interval_cases h : S.card
  · rw [Finset.card_eq_zero.1 h] at hs hq ⊢
    subst hs hq
    simp
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    rw [ha] at hs hq ⊢
    simp only [Finset.sum_singleton] at hs hq ⊢
    subst hs hq
    rw [show 2 * f a ^ 2 - f a ^ 2 = f a ^ 2 by ring, Real.sqrt_sq_eq_abs]
  · obtain ⟨a, b, hab, hab'⟩ := Finset.card_eq_two.1 h
    rw [hab'] at hs hq ⊢
    rw [Finset.sum_pair hab] at hs hq ⊢
    subst hs hq
    have hneg : f a * f b ≤ 0 := by nlinarith
    have habs : |f a| * |f b| = -(f a * f b) := by rw [← abs_mul, abs_of_nonpos hneg]
    have h2 : (|f a| + |f b|) ^ 2 = 2 * (f a ^ 2 + f b ^ 2) - (f a + f b) ^ 2 := by
      linear_combination sq_abs (f a) + sq_abs (f b) + 2 * habs
    rw [← h2, Real.sqrt_sq (by positivity)]

variable {ι : Type*} [Fintype ι]

/-- `Tr(uu* vv*) = |⟨u, v⟩|²`. -/
lemma trace_ketbra_mul_ketbra (u v : EuclideanSpace ℂ ι) :
    trace (ketbra u * ketbra v) = ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  have h : trace (ketbra u * ketbra v) = ⟪u, v⟫_ℂ * ⟪v, u⟫_ℂ := by
    simp only [trace, diag_apply, mul_apply, ketbra_apply, PiLp.inner_apply, RCLike.inner_apply,
      Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [RCLike.star_def]
    ring
  rw [h, ← inner_conj_symm v u, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `uu*` is Hermitian. -/
lemma isHermitian_ketbra (u : EuclideanSpace ℂ ι) : (ketbra u).IsHermitian :=
  (posSemidef_ketbra u).isHermitian

/-- `αuu* − βvv*` is Hermitian for real `α, β`. -/
lemma isHermitian_pureDiff (u v : EuclideanSpace ℂ ι) (α β : ℝ) :
    ((α : ℂ) • ketbra u - (β : ℂ) • ketbra v).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, (isHermitian_ketbra u).eq,
    (isHermitian_ketbra v).eq, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]

/-- `αuu* − βvv*` has rank at most `2`: its range lies in `span{u, v}`. -/
lemma rank_pureDiff_le (u v : EuclideanSpace ℂ ι) (α β : ℂ) :
    (α • ketbra u - β • ketbra v).rank ≤ 2 := by
  classical
  set X := α • ketbra u - β • ketbra v
  have hrange : LinearMap.range X.mulVecLin ≤
      Submodule.span ℂ ((({WithLp.ofLp u, WithLp.ofLp v} : Finset (ι → ℂ))) : Set (ι → ℂ)) := by
    rintro _ ⟨w, rfl⟩
    have hw : X.mulVecLin w = (α * (star (WithLp.ofLp u) ⬝ᵥ w)) • WithLp.ofLp u -
        (β * (star (WithLp.ofLp v) ⬝ᵥ w)) • WithLp.ofLp v := by
      ext x
      simp only [X, mulVecLin_apply, sub_mulVec, smul_mulVec, ketbra_eq_vecMulVec,
        vecMulVec_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
      ring
    rw [hw]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  calc X.rank = Module.finrank ℂ (LinearMap.range X.mulVecLin) := rfl
    _ ≤ Module.finrank ℂ (Submodule.span ℂ ((({WithLp.ofLp u, WithLp.ofLp v} :
          Finset (ι → ℂ))) : Set (ι → ℂ))) := Submodule.finrank_mono hrange
    _ ≤ ({WithLp.ofLp u, WithLp.ofLp v} : Finset (ι → ℂ)).card := finrank_span_finset_le_card _
    _ ≤ 2 := Finset.card_le_two

variable [DecidableEq ι]

/-- **TQI (1.184)**: `‖αuu* − βvv*‖₁ = √((α + β)² − 4αβ|⟨u, v⟩|²)` for unit vectors `u, v` and
`α, β ≥ 0`. -/
lemma traceNorm_pureDiff {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    traceNorm ((α : ℂ) • ketbra u - (β : ℂ) • ketbra v) =
      √((α + β) ^ 2 - 4 * α * β * ‖⟪u, v⟫_ℂ‖ ^ 2) := by
  set X := (α : ℂ) • ketbra u - (β : ℂ) • ketbra v
  set c := ‖⟪u, v⟫_ℂ‖
  have hX : X.IsHermitian := isHermitian_pureDiff u v α β
  have hc0 : 0 ≤ c := norm_nonneg _
  have hc1 : c ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) u v
    rw [hu, hv, one_mul] at this
    exact this
  -- `Tr X = α − β`
  have htr : ∑ j, hX.eigenvalues j = α - β := by
    have h := hX.trace_eq_sum_eigenvalues
    rw [show X.trace = ((α - β : ℝ) : ℂ) by
      simp only [X, trace_sub, trace_smul, trace_ketbra, hu, hv, smul_eq_mul]
      push_cast; ring] at h
    have h' := congrArg Complex.re h
    simpa using h'.symm
  -- `Tr X² = α² + β² − 2αβc²`
  have huu : trace (ketbra u * ketbra u) = 1 := by
    rw [trace_ketbra_mul_ketbra, inner_self_eq_norm_sq_to_K, hu]
    simp
  have hvv : trace (ketbra v * ketbra v) = 1 := by
    rw [trace_ketbra_mul_ketbra, inner_self_eq_norm_sq_to_K, hv]
    simp
  have huv : trace (ketbra u * ketbra v) = ((c ^ 2 : ℝ) : ℂ) := trace_ketbra_mul_ketbra u v
  have hvu : trace (ketbra v * ketbra u) = ((c ^ 2 : ℝ) : ℂ) := by
    rw [trace_ketbra_mul_ketbra, norm_inner_symm]
  have hsq : ∑ j, hX.eigenvalues j ^ 2 = α ^ 2 + β ^ 2 - 2 * α * β * c ^ 2 := by
    have h := trace_mul_self_of_isHermitian hX
    rw [show X * X = ((α : ℂ) * α) • (ketbra u * ketbra u) - ((α : ℂ) * β) • (ketbra u * ketbra v)
        - ((β : ℂ) * α) • (ketbra v * ketbra u) + ((β : ℂ) * β) • (ketbra v * ketbra v) by
      simp only [X, sub_mul, mul_sub, smul_mul_smul_comm]
      abel] at h
    rw [trace_add, trace_sub, trace_sub, trace_smul, trace_smul, trace_smul, trace_smul, huu, hvv,
      huv, hvu] at h
    have h' := congrArg Complex.re h
    simp only [smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.re_sum] at h'
    linear_combination -h'
  -- at most two nonzero eigenvalues
  have hcard : Fintype.card {j // hX.eigenvalues j ≠ 0} ≤ 2 := by
    rw [← hX.rank_eq_card_non_zero_eigs]
    exact rank_pureDiff_le u v α β
  have hle : (α - β) ^ 2 ≤ α ^ 2 + β ^ 2 - 2 * α * β * c ^ 2 := by
    have hc2 : c ^ 2 ≤ 1 := pow_le_one₀ hc0 hc1
    nlinarith [mul_nonneg hα hβ]
  rw [traceNorm_of_isHermitian hX, abs_add_abs_of_card_le_two _ hcard htr hsq hle]
  congr 1
  ring

/-- **TQI (1.186)** and **NC (9.99)** with the block's `D`. -/
theorem pureStates_claim : PureStates := by
  intro ι _ _ u v hu hv
  have h1 := traceNorm_pureDiff hu hv zero_le_one zero_le_one
  simp only [Complex.ofReal_one, one_smul] at h1
  have h2 : traceNorm (ketbra u - ketbra v) = 2 * √(1 - ‖⟪u, v⟫_ℂ‖ ^ 2) := by
    rw [h1, show (1 + 1 : ℝ) ^ 2 - 4 * 1 * 1 * ‖⟪u, v⟫_ℂ‖ ^ 2 =
      2 ^ 2 * (1 - ‖⟪u, v⟫_ℂ‖ ^ 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  refine ⟨fun α β hα hβ => traceNorm_pureDiff hu hv hα hβ, h2, ?_⟩
  rw [traceDist, h2]
  ring

end

end QCertBench.TRACEDIST
