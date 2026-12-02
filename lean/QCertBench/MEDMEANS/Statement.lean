import QCertBench.MEDMEANS.Defs

/-!
# MEDMEANS: the statement

The claims of item `MEDMEANS` about the definitions in `QCertBench.MEDMEANS.Defs`. Source: H.-Y. Huang,
R. Kueng, J. Preskill, arXiv:2002.08953v2 (`HKP`), Supplementary, p. 13, proof of Theorem 1: the
median-of-means guarantee, which HKP cite to [41, 55] without a proof. It is proved here as a local
derivation (AGENTS.md rule 4), with HKP's printed constants.

* `GroupChebyshev`: Chebyshev's inequality for one group mean: `N` independent copies of `X` with
  `Var X ≤ σ²` have `Pr[|mean − 𝔼X| ≥ ε] ≤ σ²/(Nε²)`.
* `MedianOfMeans` (HKP's sentence): "`K` independent sample means of size `N = 34σ²/ε²`" give a median
  of means `μ̂(N, K)` with `Pr[|μ̂(N, K) − 𝔼[X]| ≥ ε] ≤ 2e^{−K/2}`, for every median.
* `MedianOfMeansIID` (the block's form): the same when the `NK` samples are independent copies of `X`
  split into `K` groups of `N`.
* `MedianOfMeansDelta` (the block's "with probability `1 − δ`"): with `K ≥ 2 ln(2/δ)` the failure
  probability is at most `δ`.

## Modeling choices (reading choices in `ITEM.md`)

* A probability space `(Ω, P)` in any universe; `X : Ω → ℝ` with `MemLp X 2 P` (finite variance) and
  `variance X P ≤ σ²` (HKP: "a random variable with variance `σ²`"; the block: "variance at most `σ²`").
  `𝔼[X] = ∫ X dP`.
* Samples `Y k j`, measurable, each `IdentDistrib` to `X`. "`K` independent sample means": the samples in
  each group are independent, and so are the `K` group means (`MedianOfMeans`); or all `NK` samples are
  independent (`MedianOfMeansIID`).
* "`N = 34σ²/ε²`" is read as a positive integer `N ≥ 34σ²/ε²`; `K` is any natural number; `ε > 0`.
* "`Pr[|μ̂(N, K) − 𝔼[X]| ≥ ε]`" is `P.real (momFar Y 𝔼[X] ε)`: some median of the group means is at least
  `ε` away, so the bound holds for every median.
* `ln` is the natural logarithm, as HKP's `K = 2 log(2M/δ)` with `2e^{−K/2}` requires.

Auto-approved 2026-11-10 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.MEDMEANS

open MeasureTheory ProbabilityTheory QCertBench.MEDIAN

universe u

/-- **Chebyshev for one group** (the per-group step of median of means): the mean of `N` independent
copies of `X`, `Var X ≤ σ²`, is at least `ε` away from `𝔼[X]` with probability at most `σ²/(Nε²)`. -/
def GroupChebyshev : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (σ ε : ℝ) (N : ℕ) (Z : Fin N → Ω → ℝ),
    0 < ε → 0 < N → MemLp X 2 P → variance X P ≤ σ ^ 2 →
    (∀ j, Measurable (Z j)) → iIndepFun Z P → (∀ j, IdentDistrib (Z j) X P P) →
    P.real {ω | ε ≤ |groupMean Z ω - ∫ ω, X ω ∂P|} ≤ σ ^ 2 / (N * ε ^ 2)

/-- **HKP, Supplementary p. 13** (cited to [41, 55]): "Let `X` be a random variable with variance `σ²`.
Then, `K` independent sample means of size `N = 34σ²/ε²` suffice to construct a median of means
estimator `μ̂(N, K)` that obeys `Pr[|μ̂(N, K) − 𝔼[X]| ≥ ε] ≤ 2e^{−K/2}` for all `ε > 0`." The samples of
each group are independent copies of `X`, and the `K` group means are independent. -/
def MedianOfMeans : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (σ ε : ℝ) (N K : ℕ) (Y : Fin K → Fin N → Ω → ℝ),
    0 < ε → 0 < N → 34 * σ ^ 2 / ε ^ 2 ≤ N → MemLp X 2 P → variance X P ≤ σ ^ 2 →
    (∀ k j, Measurable (Y k j)) → (∀ k, iIndepFun (Y k) P) → (∀ k j, IdentDistrib (Y k j) X P P) →
    iIndepFun (fun k => groupMean (Y k)) P →
    P.real (momFar Y (∫ ω, X ω ∂P) ε) ≤ 2 * Real.exp (-(K : ℝ) / 2)

/-- **Median of means, the block's form**: `NK` independent copies of `X`, `Var X ≤ σ²`, split into `K`
groups of `N ≥ 34σ²/ε²`; every median of the group means is within `ε` of `𝔼[X]` except with
probability at most `2e^{−K/2}`. -/
def MedianOfMeansIID : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (σ ε : ℝ) (N K : ℕ) (Y : Fin K → Fin N → Ω → ℝ),
    0 < ε → 0 < N → 34 * σ ^ 2 / ε ^ 2 ≤ N → MemLp X 2 P → variance X P ≤ σ ^ 2 →
    (∀ k j, Measurable (Y k j)) → iIndepFun (fun p : Fin K × Fin N => Y p.1 p.2) P →
    (∀ k j, IdentDistrib (Y k j) X P P) →
    P.real (momFar Y (∫ ω, X ω ∂P) ε) ≤ 2 * Real.exp (-(K : ℝ) / 2)

/-- **Median of means with confidence `1 − δ`** (the block: "With `N = O(σ²/ε²)` and `K = O(log(1/δ))`
the result is within `ε` of the mean with probability `1 − δ`"): with `N ≥ 34σ²/ε²` and
`K ≥ 2 ln(2/δ)`, the failure probability is at most `δ`. -/
def MedianOfMeansDelta : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (σ ε δ : ℝ) (N K : ℕ) (Y : Fin K → Fin N → Ω → ℝ),
    0 < ε → 0 < δ → 0 < N → 34 * σ ^ 2 / ε ^ 2 ≤ N → 2 * Real.log (2 / δ) ≤ K →
    MemLp X 2 P → variance X P ≤ σ ^ 2 →
    (∀ k j, Measurable (Y k j)) → iIndepFun (fun p : Fin K × Fin N => Y p.1 p.2) P →
    (∀ k j, IdentDistrib (Y k j) X P P) →
    P.real (momFar Y (∫ ω, X ω ∂P) ε) ≤ δ

/-- The statement of item `MEDMEANS`. -/
def Statement : Prop :=
  GroupChebyshev.{u} ∧ MedianOfMeans.{u} ∧ MedianOfMeansIID.{u} ∧ MedianOfMeansDelta.{u}

end QCertBench.MEDMEANS
