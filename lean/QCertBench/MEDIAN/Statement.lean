import Mathlib

/-!
# MEDIAN: median trick (powering lemma) (statement)

Item `MEDIAN` (`items/MEDIAN/ITEM.md`), library block `median`, the target of family `MEDIAN`.
This file states; it proves nothing. `QCertBench.MEDIAN.Main` states `statement : Statement`,
which step 3 proves.

## Source

A. Montanaro, *Quantum speedup of Monte Carlo methods*, Proc. R. Soc. A 471 (2015) 20150301,
arXiv:1504.06987v3 (library source `Mont`, registry key `arxiv:1504.06987`), §2, p. 7,
**Lemma 1** (powering lemma, citing [35] = Jerrum–Valiant–Vazirani 1986). In words: let `𝒜` be a
classical or quantum algorithm whose output `μ̃` satisfies `|μ − μ̃| ≤ ε` except with probability
`γ`, for some fixed `γ < 1/2`. Then for any `δ > 0` it suffices to repeat `𝒜` `O(log 1/δ)` times
and take the median to get an estimate within `ε` of `μ` with probability at least `1 − δ`.

Montanaro gives no proof. The cited proof is M. Jerrum, L. Valiant, V. Vazirani, *Random
generation of combinatorial structures from a uniform distribution*, Theor. Comput. Sci. 43
(1986) 169–188 (library source `JVV`), **Lemma 6.1** and its proof, p. 182. It is stated for a
randomized approximation scheme (within ratio `1 + ε` with probability at least `3/4`, p. 181):
the median of `t = 12⌈−log δ⌉ + 1` runs fails only if at least `(t+1)/2` runs fail, and that
binomial tail is below `e^{−t/12} ≤ δ` by a Chernoff bound.

Formulas checked against the rendered PDF pages on 2026-10-28.

## Model (each point is a reading choice listed in `ITEM.md`)

* The `t` runs are real random variables `X 0, …, X (t-1)` on one probability space `(Ω, P)`.
  They are measurable and mutually independent (`iIndepFun`). They need not be identically
  distributed: each run only has to fail with probability at most `γ`. Repeating one algorithm
  `t` times (independent copies of one output law) is the special case; `Sanity.lean` builds it.
* Run `i` fails when `ε < |X i − μ|`. "Except with probability `γ`" is `P(run i fails) ≤ γ`.
* `IsMedian x m`: at least half of the `t` values are `≤ m` and at least half are `≥ m`. For odd
  `t` this is exactly the middle value. For even `t` it is any point between the two middle
  values (lower median, upper median, their average). The conclusion holds for every median at
  once, so it does not depend on a tie-breaking convention.
* The conclusion is the failure form: the event "some median of the outputs is more than `ε`
  from `μ`" has probability at most `δ`. Its complement is "every median is within `ε`", which
  therefore has probability at least `1 − δ` (`Sanity.lean`).
* `O(log 1/δ)`: a constant `C` is chosen after `γ` and before everything else, so `C` may depend
  on the fixed `γ` but not on `δ`, `μ`, `ε` or the estimator. Every number of runs
  `t ≥ C · log(1/δ)` suffices (natural logarithm; another base changes only `C`). For `δ ≥ 1` the
  claim is trivial.
* A closed interval `[a, b]` is `|x − (a+b)/2| ≤ (b−a)/2`, so the statement also covers JVV's
  ratio interval `[f/(1+ε), (1+ε)f]`.
-/

namespace QCertBench.MEDIAN

open MeasureTheory ProbabilityTheory

universe u

/-- `m` is a median of the values `x 0, …, x (t-1)`: at least half of them are `≤ m` and at
least half are `≥ m`. -/
def IsMedian {t : ℕ} (x : Fin t → ℝ) (m : ℝ) : Prop :=
  t ≤ 2 * (Finset.univ.filter fun i => x i ≤ m).card ∧
    t ≤ 2 * (Finset.univ.filter fun i => m ≤ x i).card

/-- **Montanaro Lemma 1** (powering lemma). For a fixed `γ < 1/2` there is a constant `C` such
that, for every `δ > 0` and every number of runs `t ≥ C · log(1/δ)`: if `t` independent real
estimates of `μ` each miss `μ` by more than `ε` with probability at most `γ`, then the
probability that some median of the `t` estimates misses `μ` by more than `ε` is at most `δ`. -/
def Statement : Prop :=
  ∀ γ : ℝ, γ < 1 / 2 →
  ∃ C : ℝ, ∀ δ : ℝ, 0 < δ →
  ∀ t : ℕ, C * Real.log (1 / δ) ≤ t →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin t → Ω → ℝ) (μ ε : ℝ),
    (∀ i, Measurable (X i)) → iIndepFun X P →
    (∀ i, P.real {ω | ε < |X i ω - μ|} ≤ γ) →
    P.real {ω | ∃ m, IsMedian (fun i => X i ω) m ∧ ε < |m - μ|} ≤ δ

end QCertBench.MEDIAN
