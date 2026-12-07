import QAlgLib.QDRIFT.Repeat

/-!
# QDRIFT: main theorem

`statement` is the theorem of item `QDRIFT`: the conjunction of the claims of
`QAlgLib.QDRIFT.Statement`, proved in `QAlgLib.QDRIFT.Channels` (`Channels`, `Average`),
`QAlgLib.QDRIFT.Series` (`Liouville`), `QAlgLib.QDRIFT.Norms` (`Generators`),
`QAlgLib.QDRIFT.Basic` (`FirstOrder`), `QAlgLib.QDRIFT.Tail` (`TailBound`),
`QAlgLib.QDRIFT.Step` (`StepBound`) and `QAlgLib.QDRIFT.Repeat` (`Repetitions`, `GateCount`).
-/

namespace QAlgLib.QDRIFT

theorem statement : Statement :=
  ⟨channels, average, liouville, generators, firstOrder, tailBound, stepBound, repetitions,
    gateCount⟩

end QAlgLib.QDRIFT
