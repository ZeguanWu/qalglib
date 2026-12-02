import QCertBench.AGGWSDP.Statement

/-!
# AGGWSDP: AGGW17 Lemma 15 through the LP sparsity fact

The fact the text cites before Lemma 15 ("any feasible LP with at most `k` constraints has a `k`-sparse optimal
solution", [Sch86, Ch. 7], p. 22) for the LP keeping `Σ_j y_j` and `bᵀy` and not decreasing `ãᵀy`, as a support
reduction (`ITEM.md`, R4): while `y ≥ 0` has three non-zero entries `i, j, k`, the direction
`d = (b_k − b_j) e_i + (b_i − b_k) e_j + (b_j − b_i) e_k` (or `e_i − e_j` when `b_i = b_j = b_k`) has `Σ_l d_l = 0`
and `bᵀd = 0`; with the sign making `ãᵀd ≥ 0`, move `y + s d` until an entry reaches `0`.
-/

namespace QCertBench.AGGWSDP

open Classical

universe v

section

variable {κ : Type*} [Fintype κ]

/-- The support of `y`. -/
noncomputable def supp (y : κ → ℝ) : Finset κ := Finset.univ.filter fun j => y j ≠ 0

lemma twoSparse_iff (y : κ → ℝ) : TwoSparse y ↔ (supp y).card ≤ 2 := Iff.rfl

/-- A non-zero direction on three support points with `Σ d = 0` and `bᵀd = 0`. -/
lemma exists_dir (b : κ → ℝ) {i j k : κ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ d : κ → ℝ, d ≠ 0 ∧ (∀ l, l ≠ i → l ≠ j → l ≠ k → d l = 0) ∧ ∑ l, d l = 0 ∧
      ∑ l, b l * d l = 0 := by
  by_cases hb : b i = b j ∧ b i = b k
  · refine ⟨Pi.single i 1 - Pi.single j 1, ?_, ?_, ?_, ?_⟩
    · intro h
      have := congr_fun h i
      simp [hij] at this
    · intro l hli hlj _
      simp [hli, hlj]
    · simp [Finset.sum_sub_distrib]
    · simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply, hb.1]
  · refine ⟨Pi.single i (b k - b j) + Pi.single j (b i - b k) + Pi.single k (b j - b i), ?_, ?_, ?_, ?_⟩
    · intro h
      have hi := congr_fun h i
      have hj := congr_fun h j
      simp [hij, hik, hjk, hij.symm] at hi hj
      apply hb
      constructor <;> linarith
    · intro l hli hlj hlk
      simp [hli, hlj, hlk]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
      ring
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring

/-- **One reduction step**: if `y ≥ 0` has at least three non-zero entries, some `y′ ≥ 0` with a smaller support
has the same `Σ_j y_j` and `bᵀy` and at least the same `aᵀy`. -/
lemma reduce_support (b a y : κ → ℝ) (hy : ∀ j, 0 ≤ y j) (h3 : 2 < (supp y).card) :
    ∃ y' : κ → ℝ, (∀ j, 0 ≤ y' j) ∧ (supp y').card < (supp y).card ∧ ∑ j, y' j = ∑ j, y j ∧
      ∑ j, b j * y' j = ∑ j, b j * y j ∧ ∑ j, a j * y j ≤ ∑ j, a j * y' j := by
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ : ∃ i j k, i ∈ supp y ∧ j ∈ supp y ∧ k ∈ supp y ∧ i ≠ j ∧ i ≠ k ∧
      j ≠ k := by
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show 3 ≤ (supp y).card by omega)
    obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.1 hTc
    exact ⟨i, j, k, hT (by simp), hT (by simp), hT (by simp), hij, hik, hjk⟩
  obtain ⟨d₀, hd0, hdsupp, hdsum, hdb⟩ := exists_dir b hij hik hjk
  -- the sign making `aᵀd ≥ 0`
  set d : κ → ℝ := if 0 ≤ ∑ l, a l * d₀ l then d₀ else -d₀ with hd
  have hdne : d ≠ 0 := by
    rw [hd]; split_ifs
    · exact hd0
    · exact neg_ne_zero.2 hd0
  have hdsupp' : ∀ l, l ≠ i → l ≠ j → l ≠ k → d l = 0 := fun l h1 h2 h3 => by
    rw [hd]; split_ifs <;> simp [hdsupp l h1 h2 h3]
  have hdsum' : ∑ l, d l = 0 := by
    rw [hd]; split_ifs
    · exact hdsum
    · simp [Finset.sum_neg_distrib, hdsum]
  have hdb' : ∑ l, b l * d l = 0 := by
    rw [hd]; split_ifs
    · exact hdb
    · simp [mul_neg, Finset.sum_neg_distrib, hdb]
  have hda : 0 ≤ ∑ l, a l * d l := by
    rw [hd]; split_ifs with h
    · exact h
    · simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      linarith
  -- some entry of `d` is negative
  have hneg : ∃ l, d l < 0 := by
    by_contra hcon
    push Not at hcon
    have hz : ∀ l, d l = 0 := by
      intro l
      have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hcon l).1 hdsum' l (Finset.mem_univ l)
      exact this
    exact hdne (funext hz)
  -- the step size
  set T := Finset.univ.filter fun l => d l < 0 with hT
  have hTne : T.Nonempty := by
    obtain ⟨l, hl⟩ := hneg
    exact ⟨l, by simp [hT, hl]⟩
  obtain ⟨l₀, hl₀T, hmin⟩ := T.exists_min_image (fun l => y l / -d l) hTne
  have hl₀ : d l₀ < 0 := by simpa [hT] using hl₀T
  have hl₀supp : l₀ ∈ supp y := by
    by_contra hcon
    have hy0 : y l₀ = 0 := by simpa [supp] using hcon
    have : l₀ = i ∨ l₀ = j ∨ l₀ = k := by
      by_contra h
      push Not at h
      have := hdsupp' l₀ h.1 h.2.1 h.2.2
      linarith
    rcases this with rfl | rfl | rfl
    · exact (by simpa [supp] using hi : y l₀ ≠ 0) hy0
    · exact (by simpa [supp] using hj : y l₀ ≠ 0) hy0
    · exact (by simpa [supp] using hk : y l₀ ≠ 0) hy0
  set s := y l₀ / -d l₀ with hs
  have hs0 : 0 ≤ s := div_nonneg (hy l₀) (by linarith)
  refine ⟨y + s • d, fun l => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hl : d l < 0
    · have := hmin l (by simp [hT, hl])
      have hpos : 0 < -d l := by linarith
      have : s * -d l ≤ y l := by
        calc s * -d l ≤ y l / -d l * -d l := mul_le_mul_of_nonneg_right this hpos.le
          _ = y l := div_mul_cancel₀ _ hpos.ne'
      linarith
    · push Not at hl
      nlinarith [hy l]
  · -- the support shrinks: `l₀` leaves it, and nothing enters
    have hsub : supp (y + s • d) ⊆ (supp y).erase l₀ := by
      intro l hl
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hl
      refine Finset.mem_erase.2 ⟨?_, ?_⟩
      · rintro rfl
        apply hl
        rw [hs, div_neg, neg_mul, div_mul_cancel₀ _ hl₀.ne]
        ring
      · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hy0
        apply hl
        rw [hy0, zero_add]
        by_cases hli : l = i
        · subst hli; exact absurd hy0 (by simpa [supp] using hi)
        by_cases hlj : l = j
        · subst hlj; exact absurd hy0 (by simpa [supp] using hj)
        by_cases hlk : l = k
        · subst hlk; exact absurd hy0 (by simpa [supp] using hk)
        rw [hdsupp' l hli hlj hlk, mul_zero]
    calc (supp (y + s • d)).card ≤ ((supp y).erase l₀).card := Finset.card_le_card hsub
      _ < (supp y).card := Finset.card_erase_lt_of_mem hl₀supp
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hdsum', mul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have : ∑ x, b x * (s * d x) = s * ∑ x, b x * d x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [this, hdb', mul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have : ∑ x, a x * (s * d x) = s * ∑ x, a x * d x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [this]
    nlinarith

/-- **The LP sparsity fact used for Lemma 15**: some 2-sparse `y′ ≥ 0` has the same `Σ_j y_j` and `bᵀy` and at
least the same `aᵀy`. -/
lemma exists_twoSparse (b a y : κ → ℝ) (hy : ∀ j, 0 ≤ y j) :
    ∃ y' : κ → ℝ, (∀ j, 0 ≤ y' j) ∧ TwoSparse y' ∧ ∑ j, y' j = ∑ j, y j ∧
      ∑ j, b j * y' j = ∑ j, b j * y j ∧ ∑ j, a j * y j ≤ ∑ j, a j * y' j := by
  induction h : (supp y).card using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    by_cases h2 : n ≤ 2
    · exact ⟨y, hy, by rw [twoSparse_iff, h]; exact h2, rfl, rfl, le_rfl⟩
    · obtain ⟨y₁, hy₁, hcard, hs, hb, ha⟩ := reduce_support b a y hy (by omega)
      obtain ⟨y₂, hy₂, h2s, hs₂, hb₂, ha₂⟩ := ih _ (h ▸ hcard) y₁ hy₁ rfl
      exact ⟨y₂, hy₂, h2s, hs₂.trans hs, hb₂.trans hb, ha.trans ha₂⟩

end

/-- **AGGW17 Lemma 15.** -/
theorem lemma15 : Lemma15.{v} := by
  intro κ _ b ã α r c' y ⟨hyb, hyr, hya, hy0⟩
  obtain ⟨y', hy'0, h2, hs, hb, ha⟩ := exists_twoSparse b ã y hy0
  refine ⟨y', ⟨by rw [hb]; exact hyb, by rw [hs]; exact hyr, hya.trans ha, hy'0⟩, h2, ?_⟩
  simp only [l1norm, abs_of_nonneg (hy'0 _), abs_of_nonneg (hy0 _)]
  exact hs

end QCertBench.AGGWSDP
