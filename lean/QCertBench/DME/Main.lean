import QCertBench.DME.Expansion
import QCertBench.DME.Error

/-!
# DME: main theorem

`statement` is the theorem of item `DME`: the conjunction of the claims of
`QCertBench.DME.Statement`, proved in `QCertBench.DME.Swap` (`PartialSwap`),
`QCertBench.DME.Expansion` (`Eq94`), `QCertBench.DME.Step` (`OneStep`), `QCertBench.DME.Channels`
(`Channels`) and `QCertBench.DME.Error` (`StepError`, `Theorem1`).
-/

namespace QCertBench.DME

theorem statement : Statement :=
  ⟨partialSwap, eq94, oneStep, channels, stepError, theorem1⟩

end QCertBench.DME
