import QCertBench.TORDERED.Statement

/-!
# DYSONTRUNC: error from truncating and discretizing the Dyson series (statement)

Item `DYSONTRUNC` (`items/DYSONTRUNC/ITEM.md`), library block `dysontrunc`, which uses block
`tordered` (item `TORDERED`). This file states; it proves nothing. `QCertBench.DYSONTRUNC.Main`
proves `statement : Statement ι`.

## Source

G. H. Low, N. Wiebe, *Hamiltonian simulation in the interaction picture*, arXiv:1805.00675v2
(library source `LW18`), §III.C, Lemma 5 (PDF p. 6, restated p. 21), proved in Appendix A,
Lemmas 11 and 12 (PDF pp. 17–21). Formulas checked on rendered pages.

Lemma 5, as printed: "Let `H(s) : [0,t] ↦ ℂ^{N×N}` be differentiable and
`⟨‖Ḣ‖⟩ := (1/t) ∫₀ᵗ ‖dH(s)/ds‖ ds`. For any `ε ∈ (0, 2^{1−e}]`, an approximation to the time ordered
operator exponential of `−iH(s)` can be constructed such that
`‖𝒯[e^{−i∫₀ᵗ H(s)ds}] − ∑_{k=0}^K (−it/M)^k B_k‖ ≤ ε`,
`B_k = ∑_{0≤m₁<⋯<m_k<M} H(m_k t/M) ⋯ H(m₁ t/M)`, if we take all the following are true.
1. `max_s ‖H(s)‖ t ≤ ln 2`.
2. `K = ⌈−1 + 2 ln(2/ε) / (ln ln(2/ε) + 1)⌉`.
3. `M ≥ max{ (16t²/ε) (⟨‖Ḣ‖⟩ + max_s ‖H(s)‖²), K² }`."

## The printed lemma is false (issue DYST-1)

Hypotheses 1 and 2 cannot both stand. For `H(s) ≡ ln 2` on `ℂ^{1×1}`, `t = 1`, `ε = 1.1·10⁻⁴` the
formula gives `K = 5`, and `M = 10⁵` satisfies 3; yet the error is about `1.55·10⁻⁴ > ε`. Refuted in
Lean: `Sanity.printedLemma5_false`. The break is at (A3)–(A5): the proof claims
`max_s ‖H(s)‖ t e < min{ln(1/ε₁), e ln 2} ≤ 1`, but under `ε₁ ≤ 2^{−e}` that minimum is
`e ln 2 ≈ 1.88`. So the proof reaches the printed `K` only when `max_s ‖H(s)‖ t e ≤ 1`, and under the
printed `max_s ‖H(s)‖ t ≤ ln 2` its (A4) and `W(x) ≥ (ln x + 1)/2` give the larger
`K ≥ −1 + 2 ln(1/ε₁) / ln(ln(1/ε₁) / ln 2)`. Hence (AGENTS.md §3 step 2) the statement gives both
things the proof supports, each with one of the two printed hypotheses unchanged:
* `Lemma5Corrected`: the printed `max_s ‖H(s)‖ t ≤ ln 2`, with `K` from the corrected denominator;
* `Lemma5ShortTime`: the printed `K`, with `max_s ‖H(s)‖ t e ≤ 1`.
Both keep the printed bound `ε` and the printed `M`.

## Model (each point is a reading choice in `ITEM.md`)

* Operators are complex matrices over a finite index `ι` (the source's `ℂ^{N×N}`), with Mathlib's
  L2 operator norm: the spectral norm of the source's p. 3, as in items `TORDERED`, `HYBRID`,
  `DUHAMEL`, `TROTTER`. `H` need not be Hermitian: Lemma 5 does not ask for it.
* `H : ℝ → Matrix ι ι ℂ` is only ever evaluated on `[0, t]`, as its definitions below show.
* "Differentiable" is differentiable at every point of `[0, t]`, one-sided at the endpoints, with the
  derivative `derivWithin H (Icc 0 t)`. `‖Ḣ‖` integrable on `[0, t]` is explicit (`Regular`): the
  printed `M ≥ (16t²/ε)⟨‖Ḣ‖⟩` is only meaningful when `⟨‖Ḣ‖⟩` is finite, and Lean's integral would
  read a non-integrable function as `0`. `C¹` is not assumed.
* `𝒯 e^{−i∫₀^s H}` is the time-ordered evolution of the block `tordered`, on `[0, t]`: `U(0) = I` and
  `U'(s) = −iH(s)U(s)` for `s ∈ [0, t]` (`IsEvolutionOn`, using `TORDERED.SolvesOn`). The later time
  stands on the left, as in `B_k`. It exists and is unique on `[0, t]` (`EvolutionExistsUnique`), and
  for `H` continuous on `ℝ` it is `TORDERED.texp` (`AgreesWithTexp`).
* `B_k` sums over the `k`-element subsets of `{0, …, M−1}`, each listed in decreasing order: these
  are exactly the tuples `0 ≤ m₁ < ⋯ < m_k < M`, with the factor `H(m_k t/M)` on the left. For `k > M`
  there is no such subset and `B_k = 0`; for `k = 0`, `B_0 = I`.
* `max_s ‖H(s)‖` is the supremum over `[0, t]` (`maxNorm`), which `H`'s continuity makes a maximum.
* `t ≥ 0`. At `t = 0` (the source's `1/t` is undefined there; Lean reads it as `0`, and `t²` removes
  it from `M`), both sides are `I`.
* `K` is exactly the printed ceiling form, `M` any natural number above the printed maximum.
-/

namespace QCertBench.DYSONTRUNC

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
open QCertBench.TORDERED (SolvesOn texp)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The generator `−iH(s)` of the evolution `𝒯 e^{−i∫ H}`. -/
noncomputable def generator (H : ℝ → Matrix ι ι ℂ) (s : ℝ) : Matrix ι ι ℂ :=
  (-Complex.I) • H s

/-- `U` is the time-ordered evolution `s ↦ 𝒯 e^{−i∫₀^s H}` on `[0, t]`: `U(0) = I` and
`U'(s) = −iH(s)U(s)` for `s ∈ [0, t]`, one-sided at the endpoints. -/
def IsEvolutionOn (H : ℝ → Matrix ι ι ℂ) (t : ℝ) (U : ℝ → Matrix ι ι ℂ) : Prop :=
  U 0 = 1 ∧ SolvesOn 0 t (generator H) 0 U

/-- `B_k = ∑_{0≤m₁<⋯<m_k<M} H(m_k t/M) ⋯ H(m₁ t/M)` (LW18 Lemma 5): a tuple is a `k`-element subset
of `{0, …, M−1}`, listed in decreasing order, so `m_k` comes first. -/
noncomputable def discreteB (H : ℝ → Matrix ι ι ℂ) (t : ℝ) (M k : ℕ) : Matrix ι ι ℂ :=
  ∑ s ∈ (Finset.range M).powersetCard k,
    ((s.sort (· ≥ ·)).map fun m : ℕ => H ((m : ℝ) * t / M)).prod

/-- The approximation of LW18 Lemma 5: `∑_{k=0}^K (−it/M)^k B_k`. -/
noncomputable def truncatedSeries (H : ℝ → Matrix ι ι ℂ) (t : ℝ) (M K : ℕ) : Matrix ι ι ℂ :=
  ∑ k ∈ Finset.range (K + 1), (-Complex.I * ((t / M : ℝ) : ℂ)) ^ k • discreteB H t M k

/-- `max_s ‖H(s)‖` over `[0, t]`. -/
noncomputable def maxNorm (H : ℝ → Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  sSup ((fun s => ‖H s‖) '' Icc 0 t)

/-- `⟨‖Ḣ‖⟩ = (1/t) ∫₀ᵗ ‖dH(s)/ds‖ ds`. -/
noncomputable def avgDeriv (H : ℝ → Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  (1 / t) * ∫ s in (0 : ℝ)..t, ‖derivWithin H (Icc 0 t) s‖

/-- `H` is differentiable on `[0, t]` and `‖Ḣ‖` is integrable there, so `⟨‖Ḣ‖⟩` is finite. -/
def Regular (H : ℝ → Matrix ι ι ℂ) (t : ℝ) : Prop :=
  DifferentiableOn ℝ H (Icc 0 t) ∧
    IntervalIntegrable (fun s => ‖derivWithin H (Icc 0 t) s‖) volume 0 t

/-- The printed `K = ⌈−1 + 2 ln(2/ε) / (ln ln(2/ε) + 1)⌉` of LW18 Lemma 5. -/
noncomputable def printedK (ε : ℝ) : ℕ :=
  ⌈-1 + 2 * Real.log (2 / ε) / (Real.log (Real.log (2 / ε)) + 1)⌉₊

/-- The `K` that LW18 (A4) and `W(x) ≥ (ln x + 1)/2` give under the printed `max_s ‖H(s)‖ t ≤ ln 2`:
`K = ⌈−1 + 2 ln(2/ε) / ln(ln(2/ε) / ln 2)⌉`. -/
noncomputable def correctedK (ε : ℝ) : ℕ :=
  ⌈-1 + 2 * Real.log (2 / ε) / Real.log (Real.log (2 / ε) / Real.log 2)⌉₊

/-- The printed bound `M ≥ max{(16t²/ε)(⟨‖Ḣ‖⟩ + max_s ‖H(s)‖²), K²}`. -/
def MBound (H : ℝ → Matrix ι ι ℂ) (t ε : ℝ) (K M : ℕ) : Prop :=
  max (16 * t ^ 2 / ε * (avgDeriv H t + maxNorm H t ^ 2)) ((K : ℝ) ^ 2) ≤ (M : ℝ)

variable (ι)

/-- **LW18 Lemma 5, with the corrected `K`**: the printed `max_s ‖H(s)‖ t ≤ ln 2`, the printed `M`,
the printed `ε`, and `K` as LW18 (A4) gives it under that hypothesis. -/
def Lemma5Corrected : Prop :=
  ∀ (H : ℝ → Matrix ι ι ℂ) (t ε : ℝ) (K M : ℕ),
    0 ≤ t → Regular H t → 0 < ε → ε ≤ (2 : ℝ) ^ (1 - Real.exp 1) →
    maxNorm H t * t ≤ Real.log 2 → K = correctedK ε → MBound H t ε K M →
    ∀ U : ℝ → Matrix ι ι ℂ, IsEvolutionOn H t U → ‖U t - truncatedSeries H t M K‖ ≤ ε

/-- **LW18 Lemma 5, on the shorter time**: the printed `K`, the printed `M`, the printed `ε`, with
`max_s ‖H(s)‖ t e ≤ 1`, which is what LW18's step from (A4) to (A5) uses. -/
def Lemma5ShortTime : Prop :=
  ∀ (H : ℝ → Matrix ι ι ℂ) (t ε : ℝ) (K M : ℕ),
    0 ≤ t → Regular H t → 0 < ε → ε ≤ (2 : ℝ) ^ (1 - Real.exp 1) →
    maxNorm H t * t * Real.exp 1 ≤ 1 → K = printedK ε → MBound H t ε K M →
    ∀ U : ℝ → Matrix ι ι ℂ, IsEvolutionOn H t U → ‖U t - truncatedSeries H t M K‖ ≤ ε

/-- The operator in LW18 Lemma 5 is well defined: for `H` continuous on `[0, t]`, the evolution
exists on `[0, t]` and is unique there. -/
def EvolutionExistsUnique : Prop :=
  ∀ (H : ℝ → Matrix ι ι ℂ) (t : ℝ), 0 ≤ t → ContinuousOn H (Icc 0 t) →
    (∃ U : ℝ → Matrix ι ι ℂ, IsEvolutionOn H t U) ∧
    ∀ U V : ℝ → Matrix ι ι ℂ, IsEvolutionOn H t U → IsEvolutionOn H t V →
      ∀ s ∈ Icc 0 t, U s = V s

/-- For `H` continuous on `ℝ`, the evolution on `[0, t]` is the `exp_T` of item `TORDERED`, with
generator `−iH`. -/
def AgreesWithTexp : Prop :=
  ∀ (H : ℝ → Matrix ι ι ℂ) (t : ℝ), Continuous H → IsEvolutionOn H t (texp (generator H) 0)

/-- The statement of item `DYSONTRUNC`: what LW18's proof supports of Lemma 5. -/
def Statement : Prop :=
  Lemma5Corrected ι ∧ Lemma5ShortTime ι ∧ EvolutionExistsUnique ι ∧ AgreesWithTexp ι

end QCertBench.DYSONTRUNC
