import QCertBench.MEDIAN.Statement

/-!
# MEDIAN: a median far from `μ` needs at least half of the values far from `μ`

The first step of the proof of JVV Lemma 6.1 (p. 182): the median fails only if many runs fail.
JVV count `(t+1)/2` failed runs for odd `t`; for any `t` and any median (`IsMedian`) the count
is at least `t/2`. Pure counting, no probability.
-/

namespace QCertBench.MEDIAN

/-- If a median `m` of the values `x` is more than `ε` from `μ`, then at least half of the
values are more than `ε` from `μ`. -/
theorem card_far_of_isMedian {t : ℕ} {x : Fin t → ℝ} {m μ ε : ℝ} (hm : IsMedian x m)
    (hfar : ε < |m - μ|) :
    t ≤ 2 * (Finset.univ.filter fun i => ε < |x i - μ|).card := by
  rcases lt_abs.1 hfar with h | h
  · -- `m > μ + ε`: every value `≥ m` is far above `μ`
    have hsub : (Finset.univ.filter fun i => m ≤ x i) ⊆
        (Finset.univ.filter fun i => ε < |x i - μ|) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [lt_abs]; left; linarith
    have := Finset.card_le_card hsub
    have := hm.2
    omega
  · -- `m < μ - ε`: every value `≤ m` is far below `μ`
    have hsub : (Finset.univ.filter fun i => x i ≤ m) ⊆
        (Finset.univ.filter fun i => ε < |x i - μ|) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [lt_abs]; right; linarith
    have := Finset.card_le_card hsub
    have := hm.1
    omega

end QCertBench.MEDIAN
