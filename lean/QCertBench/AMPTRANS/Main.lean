import QCertBench.AMPTRANS.Amplitudes
import QCertBench.AMPTRANS.Count

/-!
# AMPTRANS: main theorem

`statement` is the theorem of item `AMPTRANS`: the conjunction of the claims of
`QCertBench.AMPTRANS.Statement`, proved in `QCertBench.AMPTRANS.Comparator` (`Comparison`),
`QCertBench.AMPTRANS.Transduction` (`AfterComparison`, `Output`),
`QCertBench.AMPTRANS.Amplitudes` (`Amplitudes`, `Approximation`, `Composite`) and
`QCertBench.AMPTRANS.Count` (`Cost`).
-/

namespace QCertBench.AMPTRANS

theorem statement : Statement :=
  ⟨comparison, after_comparison_claim, output_claim, amplitudes, approximation, composite, cost⟩

end QCertBench.AMPTRANS
