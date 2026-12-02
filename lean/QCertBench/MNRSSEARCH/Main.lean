import QCertBench.MNRSSEARCH.Prob
import QCertBench.MNRSSEARCH.Cost
import QCertBench.APPROXREFL.Main

/-!
# MNRSSEARCH: the main theorem

`statement : Statement`: MNRS Proposition 2 with the controlled walk (`prop2`), the calls of
Quantum Search(P, ε) (`calls_claim`), the hybrid argument (`hybrid`), the ideal rotation
(`idealRotation`), and Theorem 7's correctness (`theorem7`) and cost (`cost7_of`), from item
APPROXREFL's accepted statement (Theorem 6, the uniqueness of `|π⟩`, the choice of `s`, the calls of
`R(P)`).
-/

namespace QCertBench.MNRSSEARCH

/-- The statement, from item APPROXREFL's. -/
theorem statement_of (hA : APPROXREFL.Statement) : Statement :=
  ⟨prop2, calls_claim hA.2.2.2.1, hybrid hA.2.2.1, idealRotation, theorem7 hA,
    cost7_of hA.2.2.2.1⟩

/-- **The statement of item MNRSSEARCH.** -/
theorem statement : Statement :=
  statement_of APPROXREFL.statement

end QCertBench.MNRSSEARCH
