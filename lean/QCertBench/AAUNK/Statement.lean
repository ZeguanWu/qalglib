import QCertBench.AA.Statement

/-!
# AAUNK: amplitude amplification with unknown success probability (statement)

Item `AAUNK` (`items/AAUNK/ITEM.md`), library block `aaunk`, using the blocks `aa`
(`QCertBench.AA.Statement`), `measure` (`QCertBench.CIRCUIT.Model`) and `bbhtavg`. This file states;
it proves nothing. `QCertBench.AAUNK.Main` states `statement : Statement`, which step 3 proves.

## Source

G. Brassard, P. Høyer, M. Mosca, A. Tapp, *Quantum amplitude amplification and estimation*,
Contemp. Math. 305 (2002), arXiv:quant-ph/0005055v1 (library source `BHMT`, registry key
`arxiv:quant-ph/0005055`), §2, pp. 8–10:
* **Theorem 3** (Quadratic speedup without knowing `a`): "There exists a quantum algorithm
  **QSearch** with the following property. Let `𝒜` be any quantum algorithm that uses no
  measurements, and let `χ : ℤ → {0, 1}` be any Boolean function. Let `a` denote the initial
  success probability of `𝒜`. Algorithm **QSearch** finds a good solution using an expected number
  of applications of `𝒜` and `𝒜⁻¹` which are in `Θ(1/√a)` if `a > 0`, and otherwise runs forever."
* **QSearch(𝒜, χ)**: 1. Set `l = 0` and let `c` be any constant such that `1 < c < 2`.
  2. Increase `l` by 1 and set `M = ⌈c^l⌉`. 3. Apply `𝒜` on the initial state `|0⟩`, and measure
  the system. If the outcome `|z⟩` is good, that is, if `χ(z) = 1`, then output `z` and stop.
  4. Initialize a register of appropriate size to the state `𝒜|0⟩`. 5. Pick an integer `j` between
  `1` and `M` uniformly at random. 6. Apply `Q^j` to the register, where `Q = Q(𝒜, χ)`.
  7. Measure the register. If the outcome `|z⟩` is good, then output `z` and stop. Otherwise, go to
  step 2.
* **Eq. (9)**, in the proof sketch: "if `0 < a < 3/4` then, for any given value of `M`, the
  probability of measuring a good solution in step 7 is lower bounded by
  `(1/2)(1 − 1/(2M√a))`". **This is false** for step 5's range (`items/BBHTAVG/ITEM.md`, issue
  BBHTAVG-2): at `a = 7/10` and `M = 4`, a value QSearch reaches at `c = 3/2`, `l = 3`, the
  probability is `0.3936`, and Eq. (9) claims at least `0.4253` (`Sanity.eq9_false_at_four`).
  `Eq9Corrected` states what holds, with `2M` replaced by `M`.

The proof sketch defers to Boyer–Brassard–Høyer–Tapp, arXiv:quant-ph/9605034v1 (library source
`BBHT`), §4, Theorem 3. Formulas were checked against rendered PDF pages on 2026-10-31.

## Model (each point is a reading choice listed in `items/AAUNK/ITEM.md`)

* `𝒜` and `S_χ` are item `AA`'s black boxes with item `AA`'s access (`𝒜` and `𝒜⁻¹`, `S_χ` alone),
  on an `n`-qubit register. A theorem holds for every unitary `U` and every `χ`. Nothing below
  depends on the value of `a`: the algorithm is fixed by `c`, and the boxes are its only input.
* Round `l` (from `0`; BHMT's `l` is `l + 1`) has `M = rangeSize c l = ⌈c^(l+1)⌉`. Step 3 runs
  `aaProgram n 0`, which is `𝒜`, and steps 4–6 run `aaProgram n j`, which is `Q^j 𝒜`. Measuring is
  item `CIRCUIT`'s measurement of all wires (`bornLaw`).
* The outcome of round `l` is a triple `(z₃, j, z₇)`. Its law `roundLaw U χ c l` is: `z₃` by Born's
  rule on `𝒜|0⟩`; independently, `j` uniform in `{1, …, M}`, and `z₇` by Born's rule on `Q^j 𝒜|0⟩`.
* A run is any family of independent rounds with these laws, on any probability space (`IsRun`).
  It carries the randomness of all rounds. A run uses a round's `j` and `z₇` only if `z₃` is bad,
  and it uses no round after it stops: this is the same process in law as drawing them only when
  needed. `Sanity.exists_run` builds a run for all `c`, `U` and `χ`.
* The run stops in the first round where `z₃` or `z₇` is good (`haltRound`, item `CIRCUIT`'s
  `runsUntil`). `output` is step 3's `z` if it is good, else step 7's; `none` if the run never stops.
* The cost is the number of applications of `𝒜` and `𝒜⁻¹` of the programs the run executes, read
  from those programs (`applications`): `S_χ`, the gates of `S₀` and the classical work are not
  counted, as in BHMT. A round that stops at step 3 pays for step 3 only. A run that never stops
  has cost `∞`.
* `Θ(1/√a)` is split. The upper half is `qsearchConst c / √a`, an explicit constant in `c` chosen
  before the boxes. The lower half is excluded (rule 5, `ITEM.md` R6). Neither BBHT's `9/2` nor any
  other constant from another source is used.
* "Runs forever" for `a = 0` is: almost surely there is no output and the cost is `∞`.
-/

namespace QCertBench.AAUNK

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AA Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

noncomputable section

variable {n : ℕ}

/-! ## The programs of a round and their cost -/

/-- The number of applications of `𝒜` and `𝒜⁻¹` in a program (BHMT's unit in Theorem 3). -/
def applications (P : AAProgram n) : ℕ :=
  P.calls Box.A Call.fwd + P.calls Box.A Call.inv

/-- The state `Q^j 𝒜|0⟩` that `aaProgram n j` leaves: step 3's state for `j = 0`, the state before
the measurement in step 7 otherwise. -/
def attemptState (U : Op n) (χ : Qubits n → Fin 2) (j : ℕ) : State n :=
  (aaProgram n j).run (boxes U χ) (ket 0)

/-- Step 2's `M` in round `l` (from `0`): `M = ⌈c^(l+1)⌉`. -/
def rangeSize (c : ℝ) (l : ℕ) : ℕ :=
  ⌈c ^ (l + 1)⌉₊

/-! ## The law of one round -/

/-- Measuring all wires of `φ`: outcome `x` has item `CIRCUIT`'s probability, as in `AA.goodProb`. -/
def bornLaw (φ : State n) : Measure (Qubits n) :=
  ∑ x, ENNReal.ofReal (prob (measProj (Function.Embedding.refl (Fin n))) φ x) • Measure.dirac x

/-- Steps 4–7 with range `M`: `j` uniform in `{1, …, M}`, then the outcome of measuring
`Q^j 𝒜|0⟩`. -/
def pickLaw (U : Op n) (χ : Qubits n → Fin 2) (M : ℕ) : Measure (ℕ × Qubits n) :=
  ∑ j ∈ Finset.Icc 1 M, (M : ℝ≥0∞)⁻¹ • (Measure.dirac j).prod (bornLaw (attemptState U χ j))

/-- The outcome of a round: step 3's outcome `z₃`, step 5's `j`, step 7's outcome `z₇`. -/
abbrev Round (n : ℕ) : Type := Qubits n × ℕ × Qubits n

/-- The law of round `l`: `z₃` by measuring `𝒜|0⟩`, and independently `(j, z₇)` by `pickLaw`. -/
def roundLaw (U : Op n) (χ : Qubits n → Fin 2) (c : ℝ) (l : ℕ) : Measure (Round n) :=
  (bornLaw (attemptState U χ 0)).prod (pickLaw U χ (rangeSize c l))

/-- A run of QSearch with parameter `c`: rounds that are independent, with the laws `roundLaw`. -/
structure IsRun (c : ℝ) (U : Op n) (χ : Qubits n → Fin 2) {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (rounds : ℕ → Ω → Round n) : Prop where
  /-- Each round is a random variable. -/
  measurable : ∀ l, Measurable (rounds l)
  /-- Each round uses fresh randomness. -/
  indep : iIndepFun rounds P
  /-- Round `l` has the law `roundLaw U χ c l`. -/
  law : ∀ l, P.map (rounds l) = roundLaw U χ c l

/-! ## What a run does -/

section Run

variable (χ : Qubits n → Fin 2) {Ω : Type u} (rounds : ℕ → Ω → Round n)

/-- The event "round `l` stops the run": step 3's or step 7's outcome is good. -/
def stopEvent (l : ℕ) : Set Ω :=
  {ω | χ (rounds l ω).1 = 1 ∨ χ (rounds l ω).2.2 = 1}

/-- The number of rounds up to and including the one that stops the run; `⊤` if none does. -/
def haltRound (ω : Ω) : ℕ∞ :=
  runsUntil (stopEvent χ rounds) ω

open Classical in
/-- QSearch's output: in the first round that stops the run, step 3's outcome if it is good, and
step 7's outcome otherwise; `none` if no round stops the run. -/
def output (ω : Ω) : Option (Qubits n) :=
  if h : ∃ l, ω ∈ stopEvent χ rounds l then
    let r := rounds (Nat.find h) ω
    if χ r.1 = 1 then some r.1 else some r.2.2
  else none

/-- The applications of `𝒜` and `𝒜⁻¹` in a round with outcome `r`: step 3's program, and, if its
outcome is bad, the program of steps 4–6. -/
def roundCost (r : Round n) : ℕ :=
  applications (aaProgram n 0) + if χ r.1 = 1 then 0 else applications (aaProgram n r.2.1)

/-- The total applications of `𝒜` and `𝒜⁻¹` in a run: the costs of the rounds it executes, which
are the rounds `l` with `l < haltRound`. -/
def cost (ω : Ω) : ℝ≥0∞ :=
  ∑' l : ℕ, if (l : ℕ∞) < haltRound χ rounds ω then (roundCost χ (rounds l ω) : ℝ≥0∞) else 0

end Run

/-! ## The claims -/

/-- The probability of a good outcome in step 7 for range `M`: `j` uniform in `{1, …, M}`, then
measuring `Q^j 𝒜|0⟩`. -/
def stepSevenProb (U : Op n) (χ : Qubits n → Fin 2) (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 M, (1 / (M : ℝ)) * goodProb χ (attemptState U χ j)

/-- **BHMT Eq. (9), corrected.** If `0 < a < 3/4` then, for any `M`, step 7 finds a good outcome
with probability at least `(1/2)(1 − 1/(M√a))`. BHMT print `2M` where this has `M`; the printed
form is false for `j ∈ {1, …, M}` (`Sanity.eq9_false_at_four`; issue BBHTAVG-2). -/
def Eq9Corrected : Prop :=
  ∀ (n : ℕ) (U : Op n) (χ : Qubits n → Fin 2), U ∈ unitaryGroup (Qubits n) ℂ →
    0 < goodProb χ (act U (ket 0)) → goodProb χ (act U (ket 0)) < 3 / 4 →
    ∀ M : ℕ, 0 < M →
      1 / 2 * (1 - 1 / (M * Real.sqrt (goodProb χ (act U (ket 0))))) ≤ stepSevenProb U χ M

/-- The explicit constant of the upper bound, for `1 < c < 2`. With `c₀ = 1 − c/2` (BHMT's `c₀`,
from `c = 2(1 − c₀)`), it is `5 c (1/(c − 1) + 1/c₀²) / c₀`. -/
def qsearchConst (c : ℝ) : ℝ :=
  5 * c * (1 / (c - 1) + 1 / (1 - c / 2) ^ 2) / (1 - c / 2)

/-- **BHMT Theorem 3**, its upper half. Fix `1 < c < 2`, which fixes QSearch and the constant. For
every unitary `𝒜`, every `χ` and every run:
* every output is good;
* if `a > 0`, then almost surely there is an output, and the expected number of applications of
  `𝒜` and `𝒜⁻¹` is at most `qsearchConst c / √a`;
* if `a = 0`, then almost surely there is no output and the number of applications is `∞`. -/
def Theorem3.{v} : Prop :=
  ∀ c : ℝ, 1 < c → c < 2 →
  ∀ (n : ℕ) (U : Op n) (χ : Qubits n → Fin 2), U ∈ unitaryGroup (Qubits n) ℂ →
  ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rounds : ℕ → Ω → Round n), IsRun c U χ P rounds →
    (∀ (ω : Ω) (z : Qubits n), output χ rounds ω = some z → χ z = 1) ∧
    (0 < goodProb χ (act U (ket 0)) →
      (∀ᵐ ω ∂P, (output χ rounds ω).isSome) ∧
      ∫⁻ ω, cost χ rounds ω ∂P ≤
        ENNReal.ofReal (qsearchConst c / Real.sqrt (goodProb χ (act U (ket 0))))) ∧
    (goodProb χ (act U (ket 0)) = 0 →
      ∀ᵐ ω ∂P, output χ rounds ω = none ∧ cost χ rounds ω = ⊤)

/-- The statement of item `AAUNK`: BHMT Eq. (9), corrected, and the upper half of BHMT Theorem 3
with its correctness and the case `a = 0`. -/
def Statement.{v} : Prop :=
  Eq9Corrected ∧ Theorem3.{v}

end

end QCertBench.AAUNK
