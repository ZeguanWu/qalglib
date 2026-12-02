import QCertBench.SZEGEDYSPEC.Markov

/-!
# SZEGEDYSPEC: the phase gap `Δ(P) ≥ 2√δ` (MNRS07, proof of Theorem 3, p. 11)

For an ergodic chain `P`, reversible with respect to its stationary `π`, `D(P) = Π^{1/2} P Π^{−1/2}`
is real symmetric and similar to `P`.
* `mem_spectrum_of_halfDiscr`: an eigenvalue of `D(P)` is an eigenvalue of `P`.
* `singular_le_lam`: a singular value `σ < 1` of `D(P)` satisfies `σ ≤ λ(P) = 1 − δ`: `σ²` is an
  eigenvalue of `D(P)² = D(P)†D(P)`, so `σ` or `−σ` is an eigenvalue of `D(P)`, hence of `P`
  (MNRS: "the singular values of `D(P)` are `|λ_0|, |λ_1|, …`").
* `exists_small_or`: on at least two states, `D(P)` has a singular value below `1`, or `λ(P) ≥ 1`;
  otherwise `D(P) = I` and `P = I`, which is not irreducible.
* `phaseGap_bound`: `Δ(P) = 2θ ≥ 2 sin θ ≥ 2√(1 − (1 − δ)²) ≥ 2√δ` for the smallest `θ`.
-/

namespace QCertBench.SZEGEDYSPEC

open Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {P : Matrix X X ℝ} {π : X → ℝ}

theorem halfDiscr_apply_of (hP : P ∈ rowStochastic ℝ X) (hπ : ∀ x, 0 < π x)
    (hrev : MARKOV.IsReversible π P) (x y : X) :
    halfDiscr P x y = ((Real.sqrt (π x) * P x y / Real.sqrt (π y) : ℝ) : ℂ) := by
  rw [halfDiscr_eq hP hπ hrev, Matrix.of_apply]

/-- `D(P)` is Hermitian: it is real and symmetric. -/
theorem halfDiscr_conjTranspose (hP : P ∈ rowStochastic ℝ X) (hπ : ∀ x, 0 < π x)
    (hrev : MARKOV.IsReversible π P) : (halfDiscr P)ᴴ = halfDiscr P := by
  ext x y
  rw [conjTranspose_apply, halfDiscr_apply_of hP hπ hrev, halfDiscr_apply_of hP hπ hrev,
    Complex.star_def, Complex.conj_ofReal]
  have h := congrArg (fun M : Matrix X X ℝ => M x y) (MARKOV.disc_transpose hπ hrev)
  simp only [transpose_apply, MARKOV.disc_apply] at h
  rw [h]

/-- **An eigenvalue of `D(P)` is an eigenvalue of `P`** (similarity by `Π^{1/2}`). -/
theorem mem_spectrum_of_halfDiscr (hP : P ∈ rowStochastic ℝ X) (hπ : ∀ x, 0 < π x)
    (hrev : MARKOV.IsReversible π P) {e : ℂ} {u : X → ℂ} (hu0 : u ≠ 0)
    (hu : halfDiscr P *ᵥ u = e • u) : e ∈ spectrum ℂ (P.map (algebraMap ℝ ℂ)) := by
  have hr : ∀ x, ((Real.sqrt (π x) : ℝ) : ℂ) ≠ 0 :=
    fun x => Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hπ x)).ne'
  set u' : X → ℂ := fun x => u x / (Real.sqrt (π x) : ℂ) with hu'
  have hu'0 : u' ≠ 0 := by
    intro h
    apply hu0
    funext x
    have := congrFun h x
    simp only [hu', Pi.zero_apply, div_eq_zero_iff] at this
    exact this.resolve_right (hr x)
  have heig : P.map (algebraMap ℝ ℂ) *ᵥ u' = e • u' := by
    funext x
    have hx := congrFun hu x
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, halfDiscr_apply_of hP hπ hrev]
      at hx
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, hu']
    have hterm : ∀ y, (P x y : ℂ) * (u y / (Real.sqrt (π y) : ℂ)) =
        (((Real.sqrt (π x) * P x y / Real.sqrt (π y) : ℝ) : ℂ) * u y) / (Real.sqrt (π x) : ℂ) := by
      intro y
      have := hr y
      have := hr x
      push_cast
      field_simp
    simp_rw [hterm]
    rw [← Finset.sum_div, hx]
    ring
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hu'0⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, heig]

/-- **A singular value `σ < 1` of `D(P)` is at most `λ(P)`.** -/
theorem singular_le_lam (hP : P ∈ rowStochastic ℝ X) (hπ : ∀ x, 0 < π x)
    (hrev : MARKOV.IsReversible π P) {σ : ℝ} (hσ1 : σ < 1)
    (h : IsSingularValue (halfDiscr P) σ) : σ ≤ MARKOV.lam P := by
  have hσ0 := h.1
  obtain ⟨x, hx⟩ := h.2.exists_hasEigenvector
  have hxe : halfDiscr P *ᵥ (halfDiscr P *ᵥ x) = ((σ : ℂ) ^ 2) • x := by
    have := Module.End.mem_eigenspace_iff.1 hx.1
    rwa [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, halfDiscr_conjTranspose hP hπ hrev] at this
  obtain ⟨e, u, hu0, hu, he⟩ : ∃ (e : ℂ) (u : X → ℂ), u ≠ 0 ∧ halfDiscr P *ᵥ u = e • u ∧
      (e = σ ∨ e = -σ) := by
    by_cases hy : halfDiscr P *ᵥ x + (σ : ℂ) • x = 0
    · refine ⟨-σ, x, hx.2, ?_, Or.inr rfl⟩
      rw [neg_smul, ← sub_eq_zero, sub_neg_eq_add, hy]
    · refine ⟨σ, halfDiscr P *ᵥ x + (σ : ℂ) • x, hy, ?_, Or.inl rfl⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hxe, smul_add, smul_smul]
      rw [sq, add_comm]
  have hspec := mem_spectrum_of_halfDiscr hP hπ hrev hu0 hu
  have he1 : e ≠ 1 := by
    rintro rfl
    rcases he with h1 | h1
    · have : σ = 1 := by exact_mod_cast h1.symm
      linarith
    · have : σ = -1 := by
        have := congrArg Complex.re h1
        simp at this
        linarith
      linarith
  have hle := MARKOV.norm_le_lam hspec he1
  rcases he with rfl | rfl
  · rwa [Complex.norm_real, Real.norm_of_nonneg hσ0] at hle
  · rwa [norm_neg, Complex.norm_real, Real.norm_of_nonneg hσ0] at hle

/-- **On at least two states, `D(P)` has a singular value below `1`, or `λ(P) ≥ 1`.** -/
theorem exists_small_or (hP : P ∈ rowStochastic ℝ X) (hirr : P.IsIrreducible)
    (hπ : ∀ x, 0 < π x) (hrev : MARKOV.IsReversible π P) (hcard : 1 < Fintype.card X) :
    (∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ IsSingularValue (halfDiscr P) σ) ∨ 1 ≤ MARKOV.lam P := by
  obtain ⟨hP0, -⟩ := mem_rowStochastic_iff_sum.1 hP
  set Dr := MARKOV.disc π P with hDr
  have hherm : Dr.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      MARKOV.disc_transpose hπ hrev]
  have hDc : ∀ x y, halfDiscr P x y = (Dr x y : ℂ) := fun x y => by
    rw [halfDiscr_apply_of hP hπ hrev, hDr, MARKOV.disc_apply]
  by_cases hD1 : Dr = 1
  · -- then `P = I`, which is not irreducible on two states
    exfalso
    have hP1 : ∀ x y, P x y = if x = y then 1 else 0 := by
      intro x y
      have h := congrArg (fun M : Matrix X X ℝ => M x y) hD1
      simp only [hDr, MARKOV.disc_apply, Matrix.one_apply] at h
      have hx := Real.sqrt_pos.2 (hπ x)
      have hy := Real.sqrt_pos.2 (hπ y)
      split_ifs at h ⊢ with hxy
      · subst hxy
        field_simp at h
        linarith
      · field_simp at h
        rw [mul_zero] at h
        rcases mul_eq_zero.1 h with h | h
        · exact absurd h hx.ne'
        · exact h
    obtain ⟨x⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨y, hyx⟩ := Fintype.exists_ne_of_one_lt_card hcard x
    obtain ⟨k, hk, hpos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hP0).1 hirr x y
    have hP1' : P = 1 := by ext a b; rw [hP1, Matrix.one_apply]
    rw [hP1', one_pow, Matrix.one_apply, ite_eq_right_iff.2 (fun h => absurd h (Ne.symm hyx))] at hpos
    exact lt_irrefl _ hpos
  · have hherm' : (Dr - 1).IsHermitian := hherm.sub isHermitian_one
    have hne : hherm'.eigenvalues ≠ 0 := fun h => hD1 (sub_eq_zero.1 (hherm'.eigenvalues_eq_zero_iff.1 h))
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    set b : X → ℝ := (hherm'.eigenvectorBasis i).ofLp with hb
    have hb0 : b ≠ 0 := by
      intro h
      apply (hherm'.eigenvectorBasis.orthonormal.ne_zero i)
      rw [← WithLp.ofLp_eq_zero]
      exact h
    set e : ℝ := 1 + hherm'.eigenvalues i with he
    have hbe : Dr *ᵥ b = e • b := by
      have h := hherm'.mulVec_eigenvectorBasis i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at h
      rw [← hb] at h
      rw [h, he, add_smul, one_smul, add_comm]
    have he1 : e ≠ 1 := by
      intro h
      apply hi
      rw [he] at h
      simpa using h
    -- the complexified eigenvector
    set bc : X → ℂ := fun x => (b x : ℂ) with hbc
    have hbc0 : bc ≠ 0 := by
      intro h
      apply hb0
      funext x
      have := congrFun h x
      simpa [hbc] using this
    have hbce : halfDiscr P *ᵥ bc = (e : ℂ) • bc := by
      funext x
      have := congrFun hbe x
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hDc, hbc]
      exact_mod_cast this
    by_cases hsmall : |e| < 1
    · left
      refine ⟨|e|, abs_nonneg e, hsmall, abs_nonneg e, ?_⟩
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hbc0⟩
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec,
        halfDiscr_conjTranspose hP hπ hrev, hbce, Matrix.mulVec_smul, hbce, smul_smul]
      congr 1
      rw [← sq, ← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
    · right
      push Not at hsmall
      have hspec := mem_spectrum_of_halfDiscr hP hπ hrev hbc0 hbce
      have hle := MARKOV.norm_le_lam hspec (by exact_mod_cast he1)
      rw [Complex.norm_real, Real.norm_eq_abs] at hle
      linarith

/-- **MNRS p. 11: `Δ(P) ≥ 2√δ`.** -/
theorem phaseGap_bound (hP : P ∈ rowStochastic ℝ X) (herg : MARKOV.IsErgodic P)
    (hs : MARKOV.IsStationary π P) (hrev : MARKOV.IsReversible π P)
    (hcard : 1 < Fintype.card X) : 2 * Real.sqrt (MARKOV.eigGap P) ≤ phaseGap P := by
  have hπ : ∀ x, 0 < π x := MARKOV.pi_pos hP herg.1 hs
  set S := {θ : ℝ | θ ∈ Set.Ioc 0 (Real.pi / 2) ∧ IsSingularValue (halfDiscr P) (Real.cos θ)}
    with hS
  have hΔ : phaseGap P = 2 * sInf S := rfl
  have hδ1 : MARKOV.eigGap P ≤ 1 := MARKOV.eigGap_le_one P
  have hlam0 := MARKOV.lam_nonneg P
  have hbound : ∀ θ ∈ S, Real.sqrt (MARKOV.eigGap P) ≤ θ := by
    rintro θ ⟨⟨h0, h1⟩, hsv⟩
    have hc0 : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
    have hc1 : Real.cos θ < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) h0
      rwa [Real.cos_zero] at this
    have hle := singular_le_lam hP hπ hrev hc1 hsv
    by_cases hδ0 : MARKOV.eigGap P ≤ 0
    · rw [Real.sqrt_eq_zero'.2 hδ0]
      exact h0.le
    · push Not at hδ0
      have hsin0 : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith [Real.pi_pos])
      have hcδ : Real.cos θ ≤ 1 - MARKOV.eigGap P := by rw [MARKOV.eigGap]; linarith
      have hsq : MARKOV.eigGap P ≤ Real.sin θ ^ 2 := by
        rw [Real.sin_sq]
        nlinarith
      calc Real.sqrt (MARKOV.eigGap P) ≤ Real.sqrt (Real.sin θ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sin θ := Real.sqrt_sq hsin0
        _ ≤ θ := Real.sin_le h0.le
  by_cases hne : S.Nonempty
  · rw [hΔ]
    have := le_csInf hne hbound
    linarith
  · rcases exists_small_or hP herg.1 hπ hrev hcard with ⟨σ, hσ0, hσ1, hsv⟩ | hlam
    · exfalso
      apply hne
      refine ⟨Real.arccos σ, ⟨Real.arccos_pos.2 hσ1, Real.arccos_le_pi_div_two.2 hσ0⟩, ?_⟩
      rwa [Real.cos_arccos (by linarith) hσ1.le]
    · have hδ0 : MARKOV.eigGap P ≤ 0 := by rw [MARKOV.eigGap]; linarith
      rw [Real.sqrt_eq_zero'.2 hδ0, mul_zero, hΔ, Set.not_nonempty_iff_eq_empty.1 hne,
        Real.sInf_empty, mul_zero]

end QCertBench.SZEGEDYSPEC
