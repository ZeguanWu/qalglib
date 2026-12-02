import QCertBench.SZEGEDYSPEC.Sanity

/-!
# SZEGEDYSPEC: the printed open interval of MNRS's phase gap (issue SZS-5)

Added on 2026-11-07 after Astra's review (note N1); not part of the statement or its proof.

MNRS07 (arXiv:quant-ph/0608026v4, p. 7) defines `Δ(P) = 2θ` with `θ` "the smallest angle in
`(0, π/2)`" such that `cos θ` is a singular value of `D(P)`. The frozen `phaseGap` uses `(0, π/2]`.
For the ergodic reversible chain with every entry `1/2` (MARKOV's `family` with uniform `π` and
`δ = 1`), the singular values of `D(P)` are `1` and `0`, so:
* no angle in the printed open interval qualifies (`open_set_empty`): the printed `Δ(P)` is undefined,
  and with `sInf ∅ = 0` the printed bound `Δ(P) ≥ 2√δ` would fail, since `δ ≥ 1`
  (`printed_open_fails`);
* `π/2` qualifies for the closed interval (`closed_mem`), as MNRS's own proof on p. 11 needs
  (`cos θ₁ = |λ₁|` with `λ₁ = 0`).
-/

namespace QCertBench.SZEGEDYSPEC

open Matrix

noncomputable section

/-- The chain with every entry `1/2`. -/
def Phalf : Matrix (Fin 2) (Fin 2) ℝ := MARKOV.Sanity.family piU 1

lemma Phalf_apply (x y : Fin 2) : Phalf x y = 1 / 2 := by
  rw [Phalf, MARKOV.Sanity.family_apply]
  split_ifs <;> norm_num [piU]

theorem half_hyps :
    Phalf ∈ rowStochastic ℝ (Fin 2) ∧ MARKOV.IsErgodic Phalf ∧ MARKOV.IsStationary piU Phalf ∧
      MARKOV.IsReversible piU Phalf ∧ 1 < Fintype.card (Fin 2) :=
  ⟨MARKOV.Sanity.family_stochastic piU_pos piU_sum (by norm_num) le_rfl,
    MARKOV.Sanity.family_ergodic piU_pos piU_sum (by norm_num) le_rfl,
    MARKOV.Sanity.family_stationary piU_pos piU_sum _, MARKOV.Sanity.family_reversible _ _,
    by simp⟩

/-- `D = [[1/2, 1/2], [1/2, 1/2]]`. -/
theorem half_halfDiscr : halfDiscr Phalf = !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2] := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [halfDiscr, Phalf_apply]

lemma half_gram : (halfDiscr Phalf)ᴴ * halfDiscr Phalf = halfDiscr Phalf := by
  rw [half_halfDiscr]
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, map_ofNat] <;> norm_num

/-- A singular value of `D` is `0` or `1`: `D†D = D` and `D² = D`. -/
theorem half_singular {σ : ℝ} (h : IsSingularValue (halfDiscr Phalf) σ) : σ = 0 ∨ σ = 1 := by
  obtain ⟨hσ0, hev⟩ := h
  rw [half_gram] at hev
  obtain ⟨x, hx⟩ := hev.exists_hasEigenvector
  have h1 : halfDiscr Phalf *ᵥ x = ((σ : ℂ) ^ 2) • x := by
    have := Module.End.mem_eigenspace_iff.1 hx.1
    rwa [Matrix.toLin'_apply] at this
  have hDD : halfDiscr Phalf * halfDiscr Phalf = halfDiscr Phalf := by
    have := half_gram
    rw [show (halfDiscr Phalf)ᴴ = halfDiscr Phalf by
      rw [half_halfDiscr]; ext x y; fin_cases x <;> fin_cases y <;>
        simp [Matrix.conjTranspose_apply]] at this
    exact this
  have e1 : halfDiscr Phalf *ᵥ (halfDiscr Phalf *ᵥ x) = (((σ : ℂ) ^ 2) ^ 2) • x := by
    rw [h1, Matrix.mulVec_smul, h1, smul_smul, ← sq]
  have e2 : halfDiscr Phalf *ᵥ (halfDiscr Phalf *ᵥ x) = ((σ : ℂ) ^ 2) • x := by
    rw [Matrix.mulVec_mulVec, hDD, h1]
  have h2 : (((σ : ℂ) ^ 2) ^ 2 - (σ : ℂ) ^ 2) • x = 0 := by
    rw [sub_smul, ← e1, ← e2, sub_self]
  have h3 : ((σ : ℂ) ^ 2) ^ 2 - (σ : ℂ) ^ 2 = 0 := (smul_eq_zero.1 h2).resolve_right hx.2
  have h4 : (σ ^ 2) ^ 2 - σ ^ 2 = 0 := by exact_mod_cast h3
  have h5 : σ ^ 2 * (σ ^ 2 - 1) = 0 := by linear_combination h4
  rcases mul_eq_zero.1 h5 with h | h
  · left; exact pow_eq_zero_iff (two_ne_zero) |>.1 h
  · right
    have : (σ - 1) * (σ + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith

/-- **No angle in MNRS's printed open interval `(0, π/2)` qualifies.** -/
theorem open_set_empty :
    {θ : ℝ | θ ∈ Set.Ioo 0 (Real.pi / 2) ∧ IsSingularValue (halfDiscr Phalf) (Real.cos θ)} = ∅ := by
  ext θ
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro ⟨h0, h1⟩ hsv
  have hc0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hc1 : Real.cos θ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) h0
    rwa [Real.cos_zero] at this
  rcases half_singular hsv with h | h <;> linarith

/-- **`π/2` qualifies for the closed interval of the frozen `phaseGap`**: `0` is a singular value. -/
theorem closed_mem :
    Real.pi / 2 ∈ {θ : ℝ | θ ∈ Set.Ioc 0 (Real.pi / 2) ∧
      IsSingularValue (halfDiscr Phalf) (Real.cos θ)} := by
  refine ⟨⟨by positivity, le_rfl⟩, ?_⟩
  rw [Real.cos_pi_div_two]
  refine ⟨le_rfl, Module.End.hasEigenvalue_of_hasEigenvector (x := ![1, -1]) ⟨?_, ?_⟩⟩
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, half_gram, half_halfDiscr]
    funext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have := congrFun h 0
    simp at this

/-- **With `sInf ∅ = 0`, the printed open interval would break the bound**: the open-interval
"`Δ(P)`" is `0`, while `2√δ ≥ 2`. -/
theorem printed_open_fails :
    2 * sInf {θ : ℝ | θ ∈ Set.Ioo 0 (Real.pi / 2) ∧
        IsSingularValue (halfDiscr Phalf) (Real.cos θ)} <
      2 * Real.sqrt (MARKOV.eigGap Phalf) := by
  rw [open_set_empty, Real.sInf_empty, mul_zero]
  have hgap : 1 ≤ MARKOV.eigGap Phalf := by
    have := MARKOV.Sanity.lam_family_le (π := piU) (δ := 1) piU_sum le_rfl
    rw [MARKOV.eigGap, Phalf]
    linarith
  have : 1 ≤ Real.sqrt (MARKOV.eigGap Phalf) := by
    rw [Real.one_le_sqrt]; exact hgap
  linarith

end

end QCertBench.SZEGEDYSPEC
