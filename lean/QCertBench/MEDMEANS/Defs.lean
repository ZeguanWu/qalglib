import QCertBench.MEDIAN.Statement

/-!
# MEDMEANS: group means and the median-of-means failure event (definitions)

Item `MEDMEANS` (`items/MEDMEANS/ITEM.md`), library block `medmeans`, the median-of-means estimator.
This file only defines; it states and proves nothing. `QCertBench.MEDMEANS.Statement` states the item's
claims. Later items (block `shadows`) build on these definitions, so every definition below is part of
the frozen statement.

## Source

H.-Y. Huang, R. Kueng, J. Preskill, *Predicting many properties of a quantum system from very few
measurements*, arXiv:2002.08953v2 (`HKP`), checked against rendered pages on 2026-11-10:

* p. 3, Algorithm 1 ("Median of means prediction"): "Split the shadow into `K` equally-sized parts and
  set `ρ̂_(k) = (1/⌊N/K⌋) ∑_{i=(k−1)⌊N/K⌋+1}^{k⌊N/K⌋} ρ̂_i`", then "Output
  `ô_i(N, K) = median{tr(O_iρ̂_(1)), …, tr(O_iρ̂_(K))}`".
* Supplementary, p. 13, proof of Theorem 1: "Let `X` be a random variable with variance `σ²`. Then, `K`
  independent sample means of size `N = 34σ²/ε²` suffice to construct a median of means estimator
  `μ̂(N, K)` that obeys `Pr[|μ̂(N, K) − 𝔼[X]| ≥ ε] ≤ 2e^{−K/2}` for all `ε > 0`", cited to [41, 55]
  without a proof.

## Model (each point is a reading choice listed in `ITEM.md`)

* The `NK` samples are `Y k j`, `k < K` the group and `j < N` the position in it: `K` groups of `N`, the
  supplementary's notation (Algorithm 1's `⌊N/K⌋` with its `N` the total).
* `groupMean Z = (1/N) ∑_j Z j`, the sample mean of a group `Z` of `N` samples.
* The estimator is any median of the `K` group means, item MEDIAN's `IsMedian`. `momFar Y μ ε` is the
  event that some median of the group means is at least `ε` away from `μ`, so a bound on it covers
  every choice of median.
-/

namespace QCertBench.MEDMEANS

open MeasureTheory ProbabilityTheory QCertBench.MEDIAN

/-- The sample mean `(1/N) ∑_{j<N} Z_j` of a group of `N` samples. -/
noncomputable def groupMean {Ω : Type*} {N : ℕ} (Z : Fin N → Ω → ℝ) : Ω → ℝ :=
  fun ω => (N : ℝ)⁻¹ * ∑ j, Z j ω

/-- The median-of-means failure event: some median (item MEDIAN's `IsMedian`) of the `K` group means
`groupMean (Y k)` is at least `ε` away from `μ`. -/
def momFar {Ω : Type*} {K N : ℕ} (Y : Fin K → Fin N → Ω → ℝ) (μ ε : ℝ) : Set Ω :=
  {ω | ∃ m, IsMedian (fun k => groupMean (Y k) ω) m ∧ ε ≤ |m - μ|}

end QCertBench.MEDMEANS
