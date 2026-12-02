import QCertBench.AAUNK.Statement

/-!
# AAUNK: BHMT Theorem 3 with both halves of `Θ` (second statement)

Item `AAUNK` (`items/AAUNK/ITEM.md`, reading R13). This file states; it proves nothing.
`Statement.lean` stays frozen as it was (AGENTS.md rule 1). This file adds the lower half of
`Θ(1/√a)`, which `Statement.lean` excluded (its reading R6) and which Astra's review of 2026-10-31
(finding F1) classified as covered by the source's proof sketch.

## Source

BHMT, arXiv:quant-ph/0005055v1, §2, Theorem 3 (p. 8): "… using an expected number of applications
of `𝒜` and `𝒜⁻¹` which are in `Θ(1/√a)` if `a > 0` …". The proof sketch's last paragraph (p. 10):
"For the lower bound, if `M` were in `o(1/√a)`, then the probability that we measure a good solution
in step 7 would be vanishingly small." The render was checked on 2026-10-31.

The sentence gives the mechanism. The steps it leaves out are local derivations recorded in
`ITEM.md`, R13: the chance of stopping in a round, the sum over the rounds, and the mean cost of the
round that is reached.

## Model

Everything is `Statement.lean`'s: QSearch, `IsRun`, `cost`. `Θ`'s lower half is written as an
explicit constant in `c` chosen before the boxes, like the upper half.
-/

namespace QCertBench.AAUNK

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AA Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

noncomputable section

/-- The explicit constant of the lower bound, for `1 < c`: `(1/4) √((c² − 1)/(56 c²))`. -/
def qsearchLowerConst (c : ℝ) : ℝ :=
  1 / 4 * Real.sqrt ((c ^ 2 - 1) / (56 * c ^ 2))

/-- **BHMT Theorem 3**, its lower half. Fix `1 < c < 2`, which fixes QSearch and the constant. For
every unitary `𝒜`, every `χ` with `a > 0` and every run, the expected number of applications of
`𝒜` and `𝒜⁻¹` is at least `qsearchLowerConst c / √a`. -/
def Theorem3Lower.{v} : Prop :=
  ∀ c : ℝ, 1 < c → c < 2 →
  ∀ (n : ℕ) (U : Op n) (χ : Qubits n → Fin 2), U ∈ unitaryGroup (Qubits n) ℂ →
  ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rounds : ℕ → Ω → Round n), IsRun c U χ P rounds →
    0 < goodProb χ (act U (ket 0)) →
    ENNReal.ofReal (qsearchLowerConst c / Real.sqrt (goodProb χ (act U (ket 0)))) ≤
      ∫⁻ ω, cost χ rounds ω ∂P

/-- The second statement of item `AAUNK`: `Statement`, and the lower half of `Θ`. Together they are
BHMT Theorem 3 in full, with Eq. (9) corrected. -/
def Statement2.{v} : Prop :=
  Statement.{v} ∧ Theorem3Lower.{v}

end

end QCertBench.AAUNK
