import QCertBench.SYMMPOLY.Sym

/-!
# SYMMPOLY: the expansion in elementary symmetric polynomials

`SymExpansion`: for multilinear `p`, `p^{sym} = a₀ + a₁V₁ + … + a_dV_d` with `d = deg p^{sym}`. The proof
compares coefficients. `indic t` is the exponent vector of `∏_{i ∈ t} x_i`.

* `V_j = ∑_{|t| = j} x^{indic t}` (Mathlib's `esymm_eq_sum_monomial`), so the coefficient of `x^m` in
  `V_j` is `1` if `m = indic t` with `|t| = j`, and `0` otherwise (`coeff_esymm`).
* A symmetric polynomial has the same coefficient at `indic t` and `indic t'` when `|t| = |t'|`
  (`coeff_indic_eq`): a permutation `σ` maps `t` onto `t'` (`exists_perm_map`), and
  `coeff (σ m) (rename σ s) = coeff m s`.
* With `a_j` the coefficient at `indic {0, …, j − 1}`: a monomial with an exponent above `1` has
  coefficient `0` on both sides (multilinear); `indic t` with `|t| ≤ d` has `a_{|t|}` on both sides;
  `indic t` with `|t| > d` has coefficient `0` on both sides (its degree `|t|` exceeds `d`).
-/

namespace QCertBench.SYMMPOLY

open MvPolynomial QCertBench.QUERYPOLY Finset

noncomputable section

variable {N : ℕ}

/-- The exponent vector of the monomial `∏_{i ∈ t} x_i`. -/
def indic (t : Finset (Fin N)) : Fin N →₀ ℕ :=
  ∑ i ∈ t, Finsupp.single i 1

lemma indic_apply (t : Finset (Fin N)) (i : Fin N) : indic t i = if i ∈ t then 1 else 0 := by
  rw [indic, Finsupp.finset_sum_apply]
  simp [Finsupp.single_apply]

lemma support_indic (t : Finset (Fin N)) : (indic t).support = t := by
  ext i
  rw [Finsupp.mem_support_iff, indic_apply]
  split_ifs with h <;> simp [h]

lemma sum_indic (t : Finset (Fin N)) : ((indic t).sum fun _ e => e) = t.card := by
  rw [Finsupp.sum, support_indic, Finset.sum_congr rfl fun i hi => by rw [indic_apply, if_pos hi]]
  simp

/-- A vector of exponents at most `1` is `indic` of its support. -/
lemma eq_indic {m : Fin N →₀ ℕ} (hm : ∀ i, m i ≤ 1) : m = indic m.support := by
  ext i
  rw [indic_apply]
  by_cases h : m i = 0
  · rw [if_neg fun hi => (Finsupp.mem_support_iff.mp hi) h, h]
  · rw [if_pos (Finsupp.mem_support_iff.mpr h)]
    have := hm i
    omega

lemma mapDomain_indic (σ : Equiv.Perm (Fin N)) (t : Finset (Fin N)) :
    Finsupp.mapDomain σ (indic t) = indic (t.map σ.toEmbedding) := by
  rw [indic, Finsupp.mapDomain_finsetSum, indic, Finset.sum_map]
  simp [Finsupp.mapDomain_single]

/-- **The coefficients of `V_j`.** -/
lemma coeff_esymm (j : ℕ) (m : Fin N →₀ ℕ) :
    (esymm (Fin N) ℝ j).coeff m = if (∀ i, m i ≤ 1) ∧ m.support.card = j then 1 else 0 := by
  classical
  rw [esymm_eq_sum_monomial, coeff_sum]
  simp only [coeff_monomial]
  change ∑ t ∈ powersetCard j univ, (if indic t = m then (1 : ℝ) else 0) = _
  split_ifs with h
  · obtain ⟨hm, hc⟩ := h
    rw [Finset.sum_eq_single m.support]
    · rw [if_pos (eq_indic hm).symm]
    · intro t _ ht
      rw [if_neg]
      intro h'
      apply ht
      rw [← h', support_indic]
    · intro hns
      exfalso
      apply hns
      simp [mem_powersetCard, hc]
  · refine Finset.sum_eq_zero fun t ht => ?_
    rw [if_neg]
    rintro rfl
    apply h
    refine ⟨fun i => ?_, ?_⟩
    · rw [indic_apply]
      split_ifs <;> omega
    · rw [support_indic]
      exact (mem_powersetCard.mp ht).2

/-- A permutation maps a finite set onto any other of the same size. -/
lemma exists_perm_map {t t' : Finset (Fin N)} (h : t.card = t'.card) :
    ∃ σ : Equiv.Perm (Fin N), t.map σ.toEmbedding = t' := by
  classical
  let e : {x // x ∈ t} ≃ {x // x ∈ t'} := Finset.equivOfCardEq h
  refine ⟨Equiv.extendSubtype e, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    rw [Equiv.toEmbedding_apply, Equiv.extendSubtype_apply_of_mem e x hx]
    exact (e ⟨x, hx⟩).2
  · rw [Finset.card_map, h]

/-- **A symmetric polynomial has the same coefficient at all monomials `∏_{i∈t} x_i` with the same
`|t|`.** -/
lemma coeff_indic_eq {s : MvPolynomial (Fin N) ℝ} (hs : s.IsSymmetric) {t t' : Finset (Fin N)}
    (h : t.card = t'.card) : s.coeff (indic t) = s.coeff (indic t') := by
  obtain ⟨σ, hσ⟩ := exists_perm_map h
  calc s.coeff (indic t) = (rename σ s).coeff (Finsupp.mapDomain σ (indic t)) :=
        (coeff_rename_mapDomain _ σ.injective _ _).symm
    _ = s.coeff (indic t') := by rw [hs σ, mapDomain_indic, hσ]

/-- `{0, …, j − 1}` has `j` elements when `j ≤ N`. -/
lemma card_low {j : ℕ} (hj : j ≤ N) : (univ.filter fun i : Fin N => i.val < j).card = j := by
  rw [← Finset.card_map Fin.valEmbedding]
  convert Finset.card_range j
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    exact ⟨⟨x, by omega⟩, hx, rfl⟩

/-- **`SymExpansion`**: for multilinear `p`, `p^{sym} = ∑_{j ≤ d} a_jV_j` with `d = deg p^{sym}`. -/
theorem symExpansion : SymExpansion := by
  intro N p hp
  classical
  have hsym : (sym p).IsSymmetric := symSymmetric N p
  have hml : IsMultilinear (sym p) := isMultilinear_sym hp
  refine ⟨fun j => (sym p).coeff (indic (univ.filter fun i : Fin N => i.val < j)), ?_⟩
  ext m
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_esymm, mul_ite, mul_one, mul_zero]
  by_cases h01 : ∀ i, m i ≤ 1
  · simp only [h01, implies_true, true_and]
    rw [Finset.sum_ite_eq]
    have hk : m.support.card ≤ N := by
      simpa using Finset.card_le_univ m.support
    split_ifs with hd
    · rw [eq_indic h01]
      exact coeff_indic_eq hsym (by rw [support_indic, card_low hk])
    · by_contra hc
      have hmem : m ∈ (sym p).support := mem_support_iff.mpr hc
      have hle := le_totalDegree hmem
      rw [eq_indic h01, sum_indic] at hle
      exact hd (mem_range.mpr (Nat.lt_succ_of_le hle))
  · have h0 : ∀ j, ¬((∀ i, m i ≤ 1) ∧ m.support.card = j) := fun j h => h01 h.1
    simp only [h0, if_false, Finset.sum_const_zero]
    by_contra hc
    exact h01 (hml m (mem_support_iff.mpr hc))

end

end QCertBench.SYMMPOLY
