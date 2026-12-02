import QCertBench.DLOG.Good
import QCertBench.DLOG.Count

/-!
# DLOG: the probability of a good outcome

Summing `goodProb` over the `p − 1` values of `j`: each good pair `(c, d)` is observed with
probability at least `(p − 1)/(20q²) ≥ 1/(40q)` (as `q` is even and `q < 2p`, so `q ≤ 2(p − 1)`),
and with at least `q/12` good pairs (`count_pairs`) some good state is observed with probability at
least `1/480`.
-/

namespace QCertBench.DLOG

open Finset

noncomputable section

open scoped Classical

theorem totals : Totals := by
  obtain ⟨P₀, hP₀⟩ := goodProb
  refine ⟨P₀, fun p g x r m k h hp => ?_⟩
  have hp3 := setting_three h
  have hpair : ∀ c d : ℕ, c < 2 ^ m → d < 2 ^ m → IsGood p (2 ^ m) r c d →
      ((p - 1 : ℕ) : ℝ) / (20 * ((2 : ℝ) ^ m) ^ 2) ≤ ∑ j ∈ range (p - 1), probOut p g x m k c d j := by
    intro c d hc hd hg
    calc ((p - 1 : ℕ) : ℝ) / (20 * ((2 : ℝ) ^ m) ^ 2)
        = ∑ _j ∈ range (p - 1), 1 / (20 * ((2 : ℝ) ^ m) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ _ := Finset.sum_le_sum fun j hj =>
          hP₀ p g x r m k h hp c d j hc hd (Finset.mem_range.1 hj) hg
  have hq : (2 : ℝ) ^ m ≤ 2 * ((p - 1 : ℕ) : ℝ) := by
    have h1 : 2 ^ m < 2 * p := h.2.2.2.2.2.1
    have hm : m ≠ 0 := by
      rintro rfl
      have := h.2.2.2.2.1
      simp at this
      omega
    have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h3 : 2 ^ m ≤ 2 * (p - 1) := by omega
    exact_mod_cast h3
  have hlow : 1 / (40 * (2 : ℝ) ^ m) ≤ ((p - 1 : ℕ) : ℝ) / (20 * ((2 : ℝ) ^ m) ^ 2) := by
    have hq0 : (0 : ℝ) < 2 ^ m := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨?_, fun c d hc hd hg => hlow.trans (hpair c d hc hd hg)⟩
  have hcount := count_pairs h
  set G := (range (2 ^ m) ×ˢ range (2 ^ m)).filter fun cd : ℕ × ℕ => IsGood p (2 ^ m) r cd.1 cd.2
  calc (1 : ℝ) / 480 = ((2 : ℝ) ^ m / 12) * (1 / (40 * (2 : ℝ) ^ m)) := by
        field_simp
        ring
    _ ≤ (G.card : ℝ) * (1 / (40 * (2 : ℝ) ^ m)) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = ∑ _cd ∈ G, 1 / (40 * (2 : ℝ) ^ m) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ cd ∈ G, ∑ j ∈ range (p - 1), probOut p g x m k cd.1 cd.2 j := by
        apply Finset.sum_le_sum
        intro cd hcd
        obtain ⟨hmem, hg⟩ := Finset.mem_filter.1 hcd
        rw [Finset.mem_product] at hmem
        exact hlow.trans
          (hpair cd.1 cd.2 (Finset.mem_range.1 hmem.1) (Finset.mem_range.1 hmem.2) hg)

end

end QCertBench.DLOG
