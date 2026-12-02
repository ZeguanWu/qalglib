import QCertBench.MEDMEANS.Statement

/-!
# MEDMEANS: a far median needs many far group means

If `m` is a median of `x₀, …, x_{K−1}` and `|m − μ| ≥ ε`, then at least half of the `x_k` satisfy
`|x_k − μ| ≥ ε`. If `m ≥ μ + ε`, every `x_k ≥ m` is at least `ε` above `μ`, and at least half of them are
`≥ m`; symmetrically if `m ≤ μ − ε`. This is the first step of Jerrum–Valiant–Vazirani's Lemma 6.1
(HKP's [41]), item MEDIAN's `card_far_of_isMedian` with the non-strict `≥ ε`.
-/

namespace QCertBench.MEDMEANS

open QCertBench.MEDIAN

/-- **A median at least `ε` from `μ` forces at least half of the values at least `ε` from `μ`.** -/
theorem card_far_of_isMedian' {K : ℕ} {x : Fin K → ℝ} {m μ ε : ℝ} (hm : IsMedian x m)
    (h : ε ≤ |m - μ|) : K ≤ 2 * (Finset.univ.filter fun k => ε ≤ |x k - μ|).card := by
  rcases le_abs'.mp h with h1 | h1
  · refine hm.1.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun k hk => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact le_abs'.mpr (Or.inl (by linarith))
  · refine hm.2.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun k hk => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact le_abs'.mpr (Or.inr (by linarith))

end QCertBench.MEDMEANS
