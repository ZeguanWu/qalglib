import QAlgLib.AMPTRANS.Amplitudes
import QAlgLib.AMPTRANS.Count

/-!
# AMPTRANS: main theorem

`statement` is the theorem of item `AMPTRANS`: the conjunction of the claims of
`QAlgLib.AMPTRANS.Statement`, proved in `QAlgLib.AMPTRANS.Comparator` (`Comparison`),
`QAlgLib.AMPTRANS.Transduction` (`AfterComparison`, `Output`),
`QAlgLib.AMPTRANS.Amplitudes` (`Amplitudes`, `Approximation`, `Composite`) and
`QAlgLib.AMPTRANS.Count` (`Cost`).
-/

namespace QAlgLib.AMPTRANS

theorem statement : Statement :=
  ⟨comparison, after_comparison_claim, output_claim, amplitudes, approximation, composite, cost⟩

end QAlgLib.AMPTRANS
