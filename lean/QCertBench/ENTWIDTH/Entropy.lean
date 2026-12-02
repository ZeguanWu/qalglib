import QCertBench.ENTWIDTH.Defs

/-!
# ENTWIDTH: properties of the von Neumann entropy

* `entropy_eq_sum_negMulLog`: `S(ρ) = Σ_λ η(λ) / ln 2` with `η(x) = −x ln x` (Mathlib's `negMulLog`).
* `entropy_eq_roots`, `entropy_eq_of_charpoly`: `S(ρ)` depends only on the characteristic polynomial, and extra zero
  roots do not change it; hence `entropy_reindex` and `entropy_extend` (a matrix placed as a block of a larger one,
  zero elsewhere).
* `entropy_nonneg`, `entropy_of_unique`: for a density matrix, `S(ρ) ≥ 0`, and `S(ρ) = 0` on a one-dimensional space.
* `entropy_le_logb_rank` (VDMB07 Eq. (14)): `S(ρ) ≤ log₂ rank ρ` for a density matrix, by the proof of NC Theorem
  11.8(2) (10th anniversary edition, book p. 513) on the support of `ρ`: the relative entropy of `ρ` to the completely
  mixed state on the support is non-negative (NC Theorem 11.1, p. 505, Eqs. (11.13)–(11.17)).
-/

namespace QCertBench.ENTWIDTH

open Matrix Polynomial
open scoped ComplexOrder

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma neg_mul_logb (x : ℝ) : -(x * Real.logb 2 x) = Real.negMulLog x / Real.log 2 := by
  rw [Real.negMulLog, Real.logb]
  ring

lemma entropy_eq_sum_negMulLog {ρ : Matrix ι ι ℂ} (h : ρ.IsHermitian) :
    entropy ρ = (∑ i, Real.negMulLog (h.eigenvalues i)) / Real.log 2 := by
  simp only [entropy, h, ↓reduceDIte]
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => neg_mul_logb _

/-- `S(ρ) = −Σ_z Re z · log₂ Re z` over the roots `z` of the characteristic polynomial. -/
lemma entropy_eq_roots {ρ : Matrix ι ι ℂ} (h : ρ.IsHermitian) :
    entropy ρ = -(ρ.charpoly.roots.map fun z : ℂ => z.re * Real.logb 2 z.re).sum := by
  simp only [entropy, h, ↓reduceDIte]
  rw [h.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  congr 1

/-- Two Hermitian matrices whose characteristic polynomials differ by a factor `X^k` have the same entropy. -/
lemma entropy_eq_of_charpoly {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (k : ℕ) (h : σ.charpoly = ρ.charpoly * X ^ k) : entropy σ = entropy ρ := by
  rw [entropy_eq_roots hρ, entropy_eq_roots hσ, h,
    roots_mul (mul_ne_zero ρ.charpoly_monic.ne_zero (pow_ne_zero _ X_ne_zero)), roots_X_pow,
    Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul,
    Multiset.sum_singleton]
  simp

lemma entropy_reindex (e : ι ≃ κ) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    entropy (reindex e e ρ) = entropy ρ :=
  entropy_eq_of_charpoly hρ (hρ.submatrix e.symm) 0 (by rw [charpoly_reindex, pow_zero, mul_one])

lemma entropy_fromBlocks_zero {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    entropy (fromBlocks ρ 0 0 (0 : Matrix κ κ ℂ)) = entropy ρ := by
  have hH : (fromBlocks ρ 0 0 (0 : Matrix κ κ ℂ)).IsHermitian :=
    hρ.fromBlocks (by simp) (by simp [IsHermitian])
  exact entropy_eq_of_charpoly hρ hH (Fintype.card κ)
    (by rw [charpoly_fromBlocks_zero₁₂, charpoly_zero])

/-- **A block placed in a larger matrix**: if `σ` has the entries of `ρ` on the image of an injective `f` and `0`
elsewhere, then `S(σ) = S(ρ)`. -/
lemma entropy_extend {f : ι → κ} (hf : Function.Injective f) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian)
    (σ : Matrix κ κ ℂ) (h : ∀ i j, σ (f i) (f j) = ρ i j)
    (h0 : ∀ k k', (k ∉ Set.range f ∨ k' ∉ Set.range f) → σ k k' = 0) : entropy σ = entropy ρ := by
  classical
  let E : ι ⊕ {k // k ∉ Set.range f} ≃ κ :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.sumCompl fun k => k ∈ Set.range f)
  have hE : σ = reindex E E (fromBlocks ρ 0 0 0) := by
    ext k k'
    rw [reindex_apply, submatrix_apply]
    rcases Classical.em (k ∈ Set.range f) with ⟨i, rfl⟩ | hk
    · rcases Classical.em (k' ∈ Set.range f) with ⟨j, rfl⟩ | hk'
      · have e1 : E.symm (f i) = Sum.inl i := E.symm_apply_eq.2 (by simp [E])
        have e2 : E.symm (f j) = Sum.inl j := E.symm_apply_eq.2 (by simp [E])
        rw [e1, e2, fromBlocks_apply₁₁, h]
      · have e1 : E.symm (f i) = Sum.inl i := E.symm_apply_eq.2 (by simp [E])
        have e2 : E.symm k' = Sum.inr ⟨k', hk'⟩ := E.symm_apply_eq.2 (by simp [E])
        rw [e1, e2, fromBlocks_apply₁₂, h0 _ _ (Or.inr hk')]
        rfl
    · have e1 : E.symm k = Sum.inr ⟨k, hk⟩ := E.symm_apply_eq.2 (by simp [E])
      rw [e1, h0 _ _ (Or.inl hk)]
      cases E.symm k' <;> rfl
  rw [hE, entropy_reindex E (hρ.fromBlocks (by simp) (by simp [IsHermitian])), entropy_fromBlocks_zero hρ]

/-! ## Density matrices -/

lemma sum_eigenvalues {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    ∑ j, hρ.eigenvalues j = 1 := by
  have h := hρ.trace_eq_sum_eigenvalues
  rw [htr] at h
  have h2 := congrArg RCLike.re h
  simp only [RCLike.one_re, map_sum, RCLike.ofReal_re] at h2
  exact h2.symm

lemma eigenvalues_le_one {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (i : ι) :
    hρ.isHermitian.eigenvalues i ≤ 1 := by
  rw [← sum_eigenvalues hρ.isHermitian htr]
  exact Finset.single_le_sum (fun j _ => hρ.eigenvalues_nonneg j) (Finset.mem_univ i)

lemma entropy_nonneg {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) : 0 ≤ entropy ρ := by
  rw [entropy_eq_sum_negMulLog hρ.isHermitian]
  exact div_nonneg (Finset.sum_nonneg fun i _ =>
    Real.negMulLog_nonneg (hρ.eigenvalues_nonneg i) (eigenvalues_le_one hρ htr i))
    (Real.log_nonneg one_le_two)

lemma entropy_of_unique [Unique ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    entropy ρ = 0 := by
  have h1 : hρ.eigenvalues default = 1 := by
    have := sum_eigenvalues hρ htr
    rwa [Fintype.sum_unique] at this
  rw [entropy_eq_sum_negMulLog hρ, Fintype.sum_unique, h1, Real.negMulLog_one, zero_div]

/-- **VDMB07 Eq. (14)**: `S(ρ) ≤ log₂ rank ρ` for a density matrix. This is NC Theorem 11.8(2) (book p. 513), "in a
`d`-dimensional Hilbert space the entropy is at most `log d`", on the support of `ρ` (dimension `r = rank ρ`, the number
of nonzero eigenvalues `λ_i`, `i ∈ S`), by NC's proof: `0 ≤ S(ρ‖I/r) = −S(ρ) + log r`. As `I/r` is diagonal in the
eigenbasis of `ρ`, this is the classical relative entropy of `(λ_i)_{i∈S}` and the uniform distribution `1/r`
(NC Eq. (11.17)), non-negative by NC Theorem 11.1 (p. 505): `ln x ≤ x − 1` at `x = (1/r)/λ_i` gives
`Σ_i λ_i ln(λ_i r) ≥ Σ_i (λ_i − 1/r) = 0` (NC Eqs. (11.13)–(11.16)). -/
lemma entropy_le_logb_rank {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    entropy ρ ≤ Real.logb 2 ρ.rank := by
  set h := hρ.isHermitian
  set lam := h.eigenvalues
  set S := Finset.univ.filter fun i => lam i ≠ 0
  have hrank : ρ.rank = S.card := by
    rw [h.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hsum : ∑ i ∈ S, lam i = 1 := by
    rw [Finset.sum_filter_ne_zero]
    exact sum_eigenvalues h htr
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  have hm : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hpos : ∀ i ∈ S, 0 < lam i := fun i hi =>
    lt_of_le_of_ne (hρ.eigenvalues_nonneg i) (Ne.symm (Finset.mem_filter.1 hi).2)
  have hent : entropy ρ = (∑ i ∈ S, Real.negMulLog (lam i)) / Real.log 2 := by
    rw [entropy_eq_sum_negMulLog h]
    congr 1
    rw [Finset.sum_filter_of_ne]
    intro i _ hi
    contrapose hi
    simp [hi]
  -- NC Theorem 11.1 for `(λ_i)_{i∈S}` and the uniform distribution: `Σ λ_i ln(λ_i r) ≥ 0`
  have hrel : 0 ≤ ∑ i ∈ S, lam i * Real.log (lam i * S.card) := by
    have hterm : ∀ i ∈ S, lam i - (S.card : ℝ)⁻¹ ≤ lam i * Real.log (lam i * S.card) := by
      intro i hi
      have hli := hpos i hi
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 (mul_pos hli hm))
      rw [Real.log_inv] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 hli.le
      have h2 : lam i * (lam i * S.card)⁻¹ = (S.card : ℝ)⁻¹ := by field_simp
      rw [mul_sub, h2, mul_one] at h3
      linarith
    calc (0 : ℝ) = ∑ i ∈ S, (lam i - (S.card : ℝ)⁻¹) := by
          rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hm.ne', sub_self]
      _ ≤ _ := Finset.sum_le_sum hterm
  -- `Σ λ_i ln(λ_i r) = −Σ η(λ_i) + ln r`, i.e. `S(ρ‖I/r) = −S(ρ) + log r` (in nats)
  have hsplit : ∀ i ∈ S, lam i * Real.log (lam i * S.card) = -Real.negMulLog (lam i) + lam i * Real.log S.card :=
    fun i hi => by
      rw [Real.log_mul (hpos i hi).ne' hm.ne', Real.negMulLog]
      ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum,
    one_mul] at hrel
  have key : ∑ i ∈ S, Real.negMulLog (lam i) ≤ Real.log S.card := by linarith
  rw [hent, hrank, Real.logb]
  exact div_le_div_of_nonneg_right key (Real.log_nonneg one_le_two)

end

end QCertBench.ENTWIDTH
