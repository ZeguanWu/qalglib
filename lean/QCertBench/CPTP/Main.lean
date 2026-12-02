import QCertBench.CPTP.Theorems

/-!
# CPTP: main theorem

`statement : Statement`: the representations of completely positive maps, trace-preserving maps and
channels, after Watrous (`TQI`) Theorem 2.22, Theorem 2.26 and Corollary 2.27. The claims
`TensorIdentity`, `AdjointMap`, `ChoiOperator` and `Proposition_2_20` are proved in
`QCertBench.CPTP.Basic`, and the three results in `QCertBench.CPTP.Theorems`.
-/

namespace QCertBench.CPTP

universe a b c d e

/-- The statement of item `CPTP`. -/
theorem statement : Statement.{a, b, c, d, e} :=
  ⟨tensorIdentity, adjointMap, choiOperator, proposition_2_20, theorem_2_22, zeroMapCase,
    theorem_2_26, corollary_2_27⟩

end QCertBench.CPTP
