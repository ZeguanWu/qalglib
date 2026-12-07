import QAlgLib.DME.Expansion
import QAlgLib.DME.Error

/-!
# DME: main theorem

`statement` is the theorem of item `DME`: the conjunction of the claims of
`QAlgLib.DME.Statement`, proved in `QAlgLib.DME.Swap` (`PartialSwap`),
`QAlgLib.DME.Expansion` (`Eq94`), `QAlgLib.DME.Step` (`OneStep`), `QAlgLib.DME.Channels`
(`Channels`) and `QAlgLib.DME.Error` (`StepError`, `Theorem1`).
-/

namespace QAlgLib.DME

theorem statement : Statement :=
  ⟨partialSwap, eq94, oneStep, channels, stepError, theorem1⟩

end QAlgLib.DME
