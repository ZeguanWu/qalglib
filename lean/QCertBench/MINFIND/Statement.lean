import QCertBench.BBHTAVG.Statement

/-!
# MINFIND: quantum minimum finding (statement)

Item `MINFIND` (`items/MINFIND/ITEM.md`), library block `minfind`, the target of family `MIN`.
It uses the blocks `aaunk` (through BBHT's exponential search, see below), `tailbounds` (Mathlib's
Markov inequality, in the proof only) and `query`, and the register model of item `BBHTAVG`
(`QCertBench.BBHTAVG.Statement`). This file states; it proves nothing.
`QCertBench.MINFIND.Main` states `statement : Statement`, which step 3 proves.

## Source

C. Dürr, P. Høyer, *A quantum algorithm for finding the minimum*, arXiv:quant-ph/9607014v2
(library source `DH`, registry key `arxiv:quant-ph/9607014`), §2. Checked against the rendered
pages on 2026-11-07.
* **The algorithm.** `T[0..N−1]` is an unsorted table of `N` items with distinct values from an
  ordered set. 1. Choose threshold index `0 ≤ y ≤ N − 1` uniformly at random. 2. Repeat the
  following and interrupt it when the total running time is more than `22.5√N + 1.4 lg² N`; then
  go to stage 2(c). (a) Initialize the memory as `∑_j (1/√N)|j⟩|y⟩`; mark every item `j` with
  `T[j] < T[y]`. (b) Apply the quantum exponential searching algorithm of [2] (BBHT). (c) Observe
  the first register: let `y′` be the outcome; if `T[y′] < T[y]`, set the threshold index `y` to
  `y′`. 3. Return `y`. "By convention, we assume that stage 2(a) takes `lg(N)` time steps and that
  one iteration in the exponential searching algorithm takes one time step. The work performed in
  the stages 1, 2(c), and 3 is not counted." `lg` is the binary logarithm (footnote 1).
* **Theorem 1.** "The algorithm given below finds the index of the minimum value with probability
  at least `1/2`. Its running time is `O(√N)`."
* **Lemma 1.** "Let `p(t, r)` be the probability that the index of the element of rank `r` will
  ever be chosen when the infinite algorithm searches among `t` elements. Then `p(t, r) = 1/r` if
  `r ≤ t`, and `p(t, r) = 0` otherwise." (The infinite algorithm is the algorithm without the
  time-out.)
* **Lemma 2.** "The expected total time used by the infinite algorithm before `y` holds the index
  of the minimum is at most `m₀ = (45/4)√N + (7/10) lg² N`."
* After Lemma 2: "Theorem 1 follows immediately from lemma 2 since after at most `2m₀`
  iterations, `T[y]` holds the minimum value with probability at least `1/2`."
* On the subroutine: "If there are `t ≥ 1` marked table entries, the quantum exponential searching
  algorithm will return one of them with equal probability after an expected number of
  `O(√(N/t))` iterations. If no entry is marked, then it will run forever." And, before Lemma 2:
  the expected number of iterations "is at most `(9/2)√(N/t)` (see [2])".

BBHT is M. Boyer, G. Brassard, P. Høyer, A. Tapp, *Tight bounds on quantum searching*,
arXiv:quant-ph/9605034v1 (library source `BBHT`), §4: the algorithm (`m = 1`, `λ = 6/5`; choose
`j` uniformly among the nonnegative integers smaller than `m`; apply `j` Grover iterations to
`|Ψ₀⟩`; observe; exit on a solution; else `m ← min(λm, √N)`), Theorem 3 and its proof, which
assumes `t ≤ 3N/4`. Checked against the rendered page 4 on 2026-11-07.

## Model (each point is a reading choice listed in `items/MINFIND/ITEM.md`)

* **The table** is `T : Fin N → α` for any linear order `α`, injective (distinct values, as
  printed). The index of the minimum is an `x` with `T x ≤ T j` for all `j`. `marked T y` is the
  set of items stage 2(a) marks; `rank T x` is `1` for the minimum.
* **BBHT's search** runs on item `BBHTAVG`'s register `Register N`, with `|Ψ₀⟩ = initialState N`
  and Grover's iteration `groverIteration A` for the marked set `A` (item `ROT2`'s `iter`).
  Round `s` (from `0`) has `m = bbhtM N s`, BBHT's recursion with `λ = 6/5`; `j` is uniform among
  the `choices N s = ⌈m⌉` nonnegative integers smaller than `m`; the outcome is observed by Born's
  rule (`observeLaw`). A search run is any family of independent rounds with these laws, on any
  probability space (`IsSearchRun`). The search stops at the first round that observes a marked
  item and outputs it (`searchOutput`); its time is the sum of the `j` of the rounds it runs
  (`searchIterations`), one step per Grover iteration as DH count.
* **A run of the algorithm** is a sequence of independent draws `draw k` on any probability space
  (`IsRun`): `draw 0` holds step 1's uniform index (its first component), and `draw (k + 1)` holds,
  for every possible threshold `y`, the rounds of the search that pass `k` runs if its threshold
  is `y` (its second component). A run uses only the components it needs: step 1's index, and in
  pass `k` the search for the threshold it holds. Drawing the others does not change the law of
  the process, as for the rounds of item `AAUNK`.
* **The infinite algorithm** (`threshold`): pass `k` holds `threshold k`; stage 2(c) replaces it
  by the search's output if that is smaller. A search that never stops leaves the run in that pass
  forever (`none` afterwards); this always happens once the threshold is the minimum.
* **Time** is DH's convention: `lg N = Real.logb 2 N` per pass for stage 2(a), one step per Grover
  iteration, nothing else (`passTime`). Lemma 2's quantity is the time of the passes whose
  threshold is not the minimum (`timeToMin`).
* **The time-out.** `interruptPass` is the first pass whose end time exceeds the cut-off. Then
  stage 2(c) observes the first register mid-search; its outcome `obs` is any function of the run
  (its law is not modeled), and the threshold is replaced if the outcome is smaller (`result`).
  `runningTime` checks the time at the end of stage 2(a) (one block of `lg N` steps, which need not
  be an integer) and after each Grover iteration.
* **The search's expected time** is bounded by `searchBound N t`: `9N/(2√(t(N − t)))` (BBHT's
  `9m₀`, `m₀ = 1/sin 2θ`) for `t ≤ 3N/4`, and `3/2` for `t > 3N/4`. DH's quoted `(9/2)√(N/t)` is
  excluded: BBHT's proof does not give it (issue MIN-1). Lemma 2 and Theorem 1 keep the printed
  constants.
* **Theorem 1** is stated for `N ≥ 2`. For `N = 1`, the search for a threshold that is the minimum
  draws `j = 0` in every round, so DH's clock never passes the cut-off and the algorithm never
  returns (`Sanity.never_returns_one`). `AfterCutoff`, DH's sentence after Lemma 2, holds for every
  `N`.
-/

namespace QCertBench.MINFIND

open QCertBench.BBHTAVG MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

noncomputable section

variable {N : ℕ}

/-! ## BBHT's exponential search (DH stage 2(b)) -/

/-- BBHT's `λ = 6/5`. -/
def lam : ℝ := 6 / 5

/-- BBHT's `m` in round `s` (from `0`): first `m = 1`, then `m ← min(λm, √N)` after each round. -/
def bbhtM (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | s + 1 => min (lam * bbhtM N s) (Real.sqrt N)

/-- The number of nonnegative integers smaller than `m` in round `s`: `j` is chosen uniformly in
`{0, …, choices N s − 1}`. -/
def choices (N s : ℕ) : ℕ :=
  ⌈bbhtM N s⌉₊

/-- Observing the register in state `φ`: outcome `i` with probability `‖φ i‖²` (Born's rule). -/
def observeLaw (φ : Register N) : Measure (Fin N) :=
  ∑ i, ENNReal.ofReal (‖φ i‖ ^ 2) • Measure.dirac i

/-- The law of round `s` of BBHT's search for the marked set `A`: `j` uniform among the nonnegative
integers smaller than `m`, then the outcome of observing the register after `j` Grover iterations
from `|Ψ₀⟩`. -/
def roundLaw (A : Finset (Fin N)) (s : ℕ) : Measure (ℕ × Fin N) :=
  ∑ j ∈ Finset.range (choices N s), ((choices N s : ℝ≥0∞)⁻¹) •
    (Measure.dirac j).prod (observeLaw ((groverIteration A ^ j) (initialState N)))

/-- A run of BBHT's search for the marked set `A`: rounds `(j, i)` that are independent, round `s`
with the law `roundLaw A s`. -/
structure IsSearchRun (A : Finset (Fin N)) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (rounds : ℕ → Ω → ℕ × Fin N) : Prop where
  /-- Each round is a random variable. -/
  measurable : ∀ s, Measurable (rounds s)
  /-- Each round uses fresh randomness. -/
  indep : iIndepFun rounds P
  /-- Round `s` has the law `roundLaw A s`. -/
  law : ∀ s, P.map (rounds s) = roundLaw A s

open Classical in
/-- What a search does with the outcomes `r s = (j, i)` of its rounds: it exits at the first round
whose observed item is marked and outputs that item; `none` if no round does (it runs forever). -/
def searchOutput (A : Finset (Fin N)) (r : ℕ → ℕ × Fin N) : Option (Fin N) :=
  if h : ∃ s, (r s).2 ∈ A then some (r (Nat.find h)).2 else none

open Classical in
/-- The Grover iterations a search performs, one time step each: the `j` of every round it runs,
that is of every round `s` before which no marked item was observed. -/
def searchIterations (A : Finset (Fin N)) (r : ℕ → ℕ × Fin N) : ℝ≥0∞ :=
  ∑' s, if ∀ i < s, (r i).2 ∉ A then ((r s).1 : ℝ≥0∞) else 0

/-! ## The table and a run of the algorithm -/

section Table

variable {α : Type*} [LinearOrder α]

/-- The items stage 2(a) marks for the threshold `y`: the indices `j` with `T[j] < T[y]`. -/
def marked (T : Fin N → α) (y : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j => T j < T y

/-- The rank of the item `x`: one more than the number of smaller items, so the minimum has rank
`1` (DH's "element of rank `r`"). -/
def rank (T : Fin N → α) (x : Fin N) : ℕ :=
  (marked T x).card + 1

/-- What a run draws in one go: an index (used for step 1 in `draw 0`) and, for each possible
threshold `y`, the outcomes of the rounds of a search (used for pass `k` in `draw (k + 1)`). -/
abbrev Draw (N : ℕ) : Type :=
  Fin N × (Fin N → ℕ → ℕ × Fin N)

/-- The uniform law on the indices `0, …, N − 1`. -/
def uniformLaw (N : ℕ) : Measure (Fin N) :=
  ∑ y, ((N : ℝ≥0∞)⁻¹) • Measure.dirac y

/-- A run of DH's algorithm on the table `T`: independent draws; step 1's index is uniform; and in
`draw (k + 1)`, the rounds for each threshold `y` form a run of BBHT's search for `marked T y`. -/
structure IsRun (T : Fin N → α) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (draw : ℕ → Ω → Draw N) : Prop where
  /-- Each draw is a random variable. -/
  measurable : ∀ k, Measurable (draw k)
  /-- Each draw uses fresh randomness. -/
  indep : iIndepFun draw P
  /-- Step 1 chooses the threshold index uniformly at random. -/
  init : P.map (fun ω => (draw 0 ω).1) = uniformLaw N
  /-- Pass `k` with threshold `y` runs BBHT's search for the items smaller than `T[y]`. -/
  search : ∀ k y, IsSearchRun (marked T y) P (fun s ω => (draw (k + 1) ω).2 y s)

variable (T : Fin N → α) {Ω : Type u} (draw : ℕ → Ω → Draw N)

/-- **The infinite algorithm.** The threshold held at the start of pass `k`: step 1's index for
`k = 0`; after pass `k`, stage 2(c) sets it to the search's output `y′` if `T[y′] < T[y]`. It is
`none` from the pass after a search that never stops, which is the case once the threshold is the
minimum. -/
def threshold : ℕ → Ω → Option (Fin N)
  | 0, ω => some (draw 0 ω).1
  | k + 1, ω => (threshold k ω).bind fun y =>
      (searchOutput (marked T y) ((draw (k + 1) ω).2 y)).map fun y' =>
        if T y' < T y then y' else y

/-- The time of pass `k` in DH's convention: `lg N` steps for stage 2(a) and one step per Grover
iteration of stage 2(b); stages 1, 2(c) and 3 are not counted. A pass that is not run takes no
time. -/
def passTime (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
  match threshold T draw k ω with
  | none => 0
  | some y => ENNReal.ofReal (Real.logb 2 N) + searchIterations (marked T y) ((draw (k + 1) ω).2 y)

/-- **Lemma 2's quantity**: the total time of the infinite algorithm before the threshold holds
the index of the minimum, that is of the passes whose threshold has a smaller item. -/
def timeToMin (ω : Ω) : ℝ≥0∞ :=
  ∑' k, match threshold T draw k ω with
    | none => 0
    | some y => if (marked T y).Nonempty then passTime T draw k ω else 0

/-- The time at the end of the first `k` passes. -/
def elapsed (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range k, passTime T draw i ω

open Classical in
/-- The pass in which the time-out `C` interrupts the run: the first pass that is run and ends
after time `C`; `none` if the total time never exceeds `C`. -/
def interruptPass (C : ℝ) (ω : Ω) : Option ℕ :=
  if h : ∃ k, (threshold T draw k ω).isSome ∧ ENNReal.ofReal C < elapsed T draw (k + 1) ω then
    some (Nat.find h)
  else none

/-- **The algorithm with time-out `C`.** After the interruption, stage 2(c) observes the first
register, with outcome `obs ω` (the state there is the search's state when it was interrupted; its
law is not modeled), and sets the threshold to it if it is smaller; stage 3 returns the threshold.
`none` if the run is never interrupted, so the algorithm returns nothing. -/
def result (C : ℝ) (obs : Ω → Fin N) (ω : Ω) : Option (Fin N) :=
  match interruptPass T draw C ω with
  | none => none
  | some k =>
    match threshold T draw k ω with
    | none => none
    | some y => if T (obs ω) < T y then some (obs ω) else some y

/-- The running time of the algorithm with time-out `C`, when it is interrupted in pass `k`, with
`τ` the time at the end of stage 2(a) of that pass: `τ` if `τ > C`; otherwise the time after the
first Grover iteration that ends after `C`, which is `τ + ⌊C − τ⌋ + 1`. (`0` for a run that is
never interrupted; the claims below speak only of interrupted runs.) -/
def runningTime (C : ℝ) (ω : Ω) : ℝ :=
  match interruptPass T draw C ω with
  | none => 0
  | some k =>
    let τ := (elapsed T draw k ω).toReal + Real.logb 2 N
    if C < τ then τ else τ + ((⌊C - τ⌋₊ : ℕ) : ℝ) + 1

end Table

/-! ## The claims -/

/-- The bound on the expected Grover iterations of BBHT's search with `t` marked items among `N`
that the proof gives: `9N/(2√(t(N − t)))` if `t ≤ 3N/4`, which is BBHT's `9m₀` with
`m₀ = 1/sin(2θ)`, `sin²θ = t/N`; and `3/2` if `t > 3N/4`. -/
def searchBound (N t : ℕ) : ℝ :=
  if 4 * t ≤ 3 * N then 9 * N / (2 * Real.sqrt (t * ((N : ℝ) - t))) else 3 / 2

/-- **The subroutine, as DH use it.** For every marked set `A` and every search run: every output
is marked; if `A` is nonempty, the output is each marked item with probability `1/t` (so the
search stops almost surely), and the expected number of Grover iterations is at most
`searchBound N t`; if `A` is empty, there is no output, and for `N ≥ 2` the number of iterations
is infinite almost surely ("it will run forever"). -/
def SearchFacts.{v} : Prop :=
  ∀ (N : ℕ) (A : Finset (Fin N)) (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (rounds : ℕ → Ω → ℕ × Fin N), IsSearchRun A P rounds →
    (∀ (ω : Ω) (x : Fin N), searchOutput A (fun s => rounds s ω) = some x → x ∈ A) ∧
    (A.Nonempty →
      (∀ x ∈ A, P {ω | searchOutput A (fun s => rounds s ω) = some x} = ((A.card : ℝ≥0∞))⁻¹) ∧
      ∫⁻ ω, searchIterations A (fun s => rounds s ω) ∂P ≤
        ENNReal.ofReal (searchBound N A.card)) ∧
    (A = ∅ → (∀ ω, searchOutput A (fun s => rounds s ω) = none) ∧
      (2 ≤ N → ∀ᵐ ω ∂P, searchIterations A (fun s => rounds s ω) = ⊤))

/-- **DH Lemma 1.** For every table with distinct values and every run of the infinite algorithm:
* searching among all `N` items (step 1), the item of rank `r` is ever chosen with probability
  `1/r`;
* `p(t, r)`: if the threshold in pass `k` is `y`, so that the algorithm then searches among the
  `t = |marked T y|` items below it, the item `x` of rank `r` is chosen in a later pass with
  probability `1/r` if `r ≤ t` and `0` otherwise, given the threshold `y` in pass `k`. -/
def Lemma1.{v} : Prop :=
  ∀ (N : ℕ) (α : Type) [LinearOrder α] (T : Fin N → α), Function.Injective T →
  ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (draw : ℕ → Ω → Draw N), IsRun T P draw →
    (∀ x : Fin N, P {ω | ∃ k, threshold T draw k ω = some x} = ((rank T x : ℝ≥0∞))⁻¹) ∧
    (∀ (k : ℕ) (y x : Fin N),
      P {ω | threshold T draw k ω = some y ∧ ∃ k' > k, threshold T draw k' ω = some x} =
        P {ω | threshold T draw k ω = some y} *
          (if rank T x ≤ (marked T y).card then ((rank T x : ℝ≥0∞))⁻¹ else 0))

/-- **DH Lemma 2.** The expected total time of the infinite algorithm before the threshold holds
the index of the minimum is at most `m₀ = (45/4)√N + (7/10) lg² N`. -/
def Lemma2.{v} : Prop :=
  ∀ (N : ℕ) (α : Type) [LinearOrder α] (T : Fin N → α), Function.Injective T →
  ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (draw : ℕ → Ω → Draw N), IsRun T P draw →
    ∫⁻ ω, timeToMin T draw ω ∂P ≤
      ENNReal.ofReal (45 / 4 * Real.sqrt N + 7 / 10 * Real.logb 2 N ^ 2)

/-- DH's time-out `22.5√N + 1.4 lg² N`, which is `2m₀`. -/
def cutoff (N : ℕ) : ℝ :=
  45 / 2 * Real.sqrt N + 7 / 5 * Real.logb 2 N ^ 2

/-- **DH's sentence after Lemma 2**: by time `2m₀`, the infinite algorithm's threshold holds the
index of the minimum with probability at least `1/2`. -/
def AfterCutoff.{v} : Prop :=
  ∀ (N : ℕ) (α : Type) [LinearOrder α] (T : Fin N → α), Function.Injective T →
  ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (draw : ℕ → Ω → Draw N), IsRun T P draw →
    1 / 2 ≤ P {ω | ∃ (k : ℕ) (x : Fin N), threshold T draw k ω = some x ∧ (∀ j, T x ≤ T j) ∧
      elapsed T draw k ω ≤ ENNReal.ofReal (cutoff N)}

/-- **DH Theorem 1**, for `N ≥ 2`. A constant `C₀` comes first. For every table with distinct
values, every run and every outcome `obs` of the final observation: the algorithm with DH's
time-out stops almost surely; it returns the index of the minimum with probability at least
`1/2`; and every run that stops has running time at most `22.5√N + 1.4 lg² N + lg N + 1`, which is
at most `C₀ √N`. -/
def Theorem1.{v} : Prop :=
  ∃ C₀ : ℝ, ∀ (N : ℕ), 2 ≤ N →
  ∀ (α : Type) [LinearOrder α] (T : Fin N → α), Function.Injective T →
  ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (draw : ℕ → Ω → Draw N), IsRun T P draw → ∀ obs : Ω → Fin N,
    (∀ᵐ ω ∂P, (interruptPass T draw (cutoff N) ω).isSome) ∧
    1 / 2 ≤ P {ω | ∃ x, result T draw (cutoff N) obs ω = some x ∧ ∀ j, T x ≤ T j} ∧
    ∀ (ω : Ω) (k : ℕ), interruptPass T draw (cutoff N) ω = some k →
      runningTime T draw (cutoff N) ω ≤ cutoff N + Real.logb 2 N + 1 ∧
      runningTime T draw (cutoff N) ω ≤ C₀ * Real.sqrt N

/-- The statement of item `MINFIND`: the subroutine as DH use it, Lemmas 1 and 2, the sentence
after Lemma 2, and Theorem 1. -/
def Statement.{v} : Prop :=
  SearchFacts.{v} ∧ Lemma1.{v} ∧ Lemma2.{v} ∧ AfterCutoff.{v} ∧ Theorem1.{v}

end

end QCertBench.MINFIND
