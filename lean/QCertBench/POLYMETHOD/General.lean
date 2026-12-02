import QCertBench.POLYMETHOD.Basic

/-!
# POLYMETHOD: Theorems 4.3, 4.8 and 4.5

* `theorem43`, `theorem48` (pp. 5): the acceptance probability of a `T`-query network is a
  multilinear polynomial of degree at most `2T` (Lemma 4.2, item QUERYPOLY); for an exact network it
  represents `f`, for a bounded-error one it approximates `f` ("If `f(X) = 0` then we should have
  `P(X) ≤ 1/3`, and if `f(X) = 1` then `P(X) ≥ 2/3`").
* `theorem45_of` (p. 5): `f` takes one value `c` on at least `(N + 1)/2` of the weights `0, …, N`;
  the probability `P` of the conclusive answer `1 − c` is `0` where `f = c` and `> 1/2` where `f ≠ c`;
  its symmetrization `q` (Lemma 3.2, item SYMMPOLY) is a nonzero polynomial of degree at most `2T`
  with at least `(N + 1)/2` zeros. The SYMMPOLY facts enter as hypotheses `hSV`, `hL`, discharged in
  `Main` by item SYMMPOLY's proofs.
-/

namespace QCertBench.POLYMETHOD

open MvPolynomial QCertBench.ADVPOS QCertBench.QUERYPOLY QCertBench.SYMMPOLY Finset

noncomputable section

lemma fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := Fin.exists_fin_two.mp ⟨a, rfl⟩

/-- **Theorem 4.3**: `Q_E(f) ≥ deg(f)/2`. -/
theorem theorem43 : Theorem43 := by
  intro N Z _ _ A B f hA
  obtain ⟨Q, hml, hdeg, hQ⟩ := lemma42_fin A B
  exact Nat.sInf_le ⟨Q, hml, hdeg, fun x => by rw [hQ x]; exact hA x⟩

/-- **Theorem 4.8**: `Q₂(f) ≥ deg~(f)/2`. -/
theorem theorem48 : Theorem48 := by
  intro N Z _ _ A B f hA
  obtain ⟨Q, hml, hdeg, hQ⟩ := lemma42_fin A B
  refine Nat.sInf_le ⟨Q, hml, hdeg, fun x => ?_⟩
  rw [hQ x]
  obtain ⟨h1, h0⟩ := hA x
  have hn := accProb_nonneg A B x
  have hl := accProb_le_one A B x
  rcases fin_two_cases (f x) with h | h
  · have := h0 h
    rw [h, bitR, abs_le]
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
    constructor <;> linarith
  · have := h1 h
    rw [h, bitR, abs_le]
    simp only [Fin.val_one, Nat.cast_one]
    constructor <;> linarith

/-- **Theorem 4.5**: a zero-error network for a non-constant symmetric `f` makes at least
`(N + 1)/4` queries. -/
theorem theorem45_of (hSV : SymValue) (hL : SYMMPOLY.Lemma32) : Theorem45 := by
  intro N Z _ _ A B₀ B₁ f hsym hnc hA
  obtain ⟨-, hA⟩ := hA
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Fin 2, g = fun k => f (ptW N k) := ⟨_, rfl⟩
  have hfg : ∀ x, f x = g (SYMMPOLY.weight x) := fun x => by rw [hg]; exact sym_eq_ptW hsym x
  -- the value `c` taken on at least `(N + 1)/2` weights
  have hsum : ((range (N + 1)).filter fun k => g k = 0).card +
      ((range (N + 1)).filter fun k => g k = 1).card = N + 1 := by
    have h := card_filter_add_card_filter_not (s := range (N + 1)) (p := fun k => g k = 0)
    have e : ((range (N + 1)).filter fun k => ¬ g k = 0) =
        (range (N + 1)).filter fun k => g k = 1 := by
      ext k
      simp only [mem_filter]
      rcases fin_two_cases (g k) with h | h <;> simp [h]
    rw [e, card_range] at h
    exact h
  obtain ⟨c, hc⟩ : ∃ c : Fin 2,
      N + 1 ≤ 2 * ((range (N + 1)).filter fun k => g k = c).card := by
    by_cases h0 : N + 1 ≤ 2 * ((range (N + 1)).filter fun k => g k = 0).card
    · exact ⟨0, h0⟩
    · exact ⟨1, by omega⟩
  -- the probability of the conclusive answer `1 − c`
  obtain ⟨B, hB⟩ : ∃ B, B = if c = 1 then B₀ else B₁ := ⟨_, rfl⟩
  have hzero : ∀ x, f x = c → accProb A B x = 0 := by
    intro x hx
    have := (hA x).1
    rw [hx, ← hB] at this
    exact this
  have hpos : ∀ x, f x ≠ c → 1 / 2 < accProb A B x := by
    intro x hx
    have h1 := (hA x).1
    have h2 := (hA x).2
    rcases fin_two_cases c with rfl | rfl
    · have hfx : f x = 1 := by
        rcases fin_two_cases (f x) with h | h
        · exact absurd h hx
        · exact h
      rw [hfx, if_pos rfl] at h1
      rw [hB, if_neg (by decide)]
      linarith
    · have hfx : f x = 0 := by
        rcases fin_two_cases (f x) with h | h
        · exact h
        · exact absurd h hx
      rw [hfx, if_neg (by decide)] at h1
      rw [hB, if_pos rfl]
      linarith
  obtain ⟨Q, hml, hdeg, hQ⟩ := lemma42_fin A B
  obtain ⟨q, hq, hqx⟩ := sym_avg hSV hL Q hml
  -- `q` vanishes on the weights where `f = c`
  set K := (range (N + 1)).filter fun k => g k = c with hK
  have hroot : ∀ k ∈ K, q.eval (k : ℝ) = 0 := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
    have hkN : k ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hk1)
    rw [← weight_ptW hkN, hqx]
    apply avg_eq
    intro π
    rw [hQ]
    apply hzero
    rw [hfg, weight_comp, weight_ptW hkN]
    exact hk2
  -- `q ≠ 0`: a weight where `f ≠ c`
  obtain ⟨k₀, hk₀N, hk₀⟩ : ∃ k ≤ N, g k ≠ c := by
    by_contra hall
    push_neg at hall
    apply hnc
    intro x y
    rw [hfg x, hfg y, hall _ (weight_le x), hall _ (weight_le y)]
  have hq0 : q ≠ 0 := by
    intro h0
    have : 1 / 2 < q.eval (k₀ : ℝ) := by
      rw [← weight_ptW hk₀N, hqx]
      apply avg_gt
      intro π
      rw [hQ]
      apply hpos
      rw [hfg, weight_comp, weight_ptW hk₀N]
      exact hk₀
    rw [h0, Polynomial.eval_zero] at this
    linarith
  have hcard := card_le_natDegree hq0 (K.image fun k : ℕ => (k : ℝ)) (by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hs
    exact hroot k hk)
  rw [card_image_of_injective _ Nat.cast_injective] at hcard
  have h4 : N + 1 ≤ 4 * A.queries := by omega
  have h4' : ((N : ℝ) + 1) ≤ 4 * (A.queries : ℝ) := by exact_mod_cast h4
  linarith

end

end QCertBench.POLYMETHOD
