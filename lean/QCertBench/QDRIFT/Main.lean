import QCertBench.QDRIFT.Repeat

/-!
# QDRIFT: main theorem

`statement` is the theorem of item `QDRIFT`: the conjunction of the claims of
`QCertBench.QDRIFT.Statement`, proved in `QCertBench.QDRIFT.Channels` (`Channels`, `Average`),
`QCertBench.QDRIFT.Series` (`Liouville`), `QCertBench.QDRIFT.Norms` (`Generators`),
`QCertBench.QDRIFT.Basic` (`FirstOrder`), `QCertBench.QDRIFT.Tail` (`TailBound`),
`QCertBench.QDRIFT.Step` (`StepBound`) and `QCertBench.QDRIFT.Repeat` (`Repetitions`, `GateCount`).
-/

namespace QCertBench.QDRIFT

theorem statement : Statement :=
  ⟨channels, average, liouville, generators, firstOrder, tailBound, stepBound, repetitions,
    gateCount⟩

end QCertBench.QDRIFT
