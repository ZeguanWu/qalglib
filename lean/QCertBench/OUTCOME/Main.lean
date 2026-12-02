import QCertBench.OUTCOME.Basic

/-!
# OUTCOME: main theorem

`QCertBench.OUTCOME.statement` proves the item's frozen statement: TQI Proposition 3.5, NC
Theorem 9.1 with a two-outcome projective measurement attaining it, NC (9.22) for projectors and
for positive `P ≤ I`, and the block's pure-state bound with de Wolf's computational-basis form.
-/

namespace QCertBench.OUTCOME

/-- **Item `OUTCOME`.** -/
theorem statement : Statement :=
  ⟨measuredNorm_claim, measurementBound_claim, projectorFormula_claim, pureStates_claim⟩

end QCertBench.OUTCOME
