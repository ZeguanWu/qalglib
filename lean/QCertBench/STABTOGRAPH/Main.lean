import QCertBench.STABTOGRAPH.Reduce

/-!
# STABTOGRAPH: the main theorem

`QCertBench.STABTOGRAPH.statement : Statement`, assembled from `Binary` (`LocalSymplectic`,
`BinaryReduction`) and `Reduce` (`Theorem1`, `GraphBasisStates`, `Proposition4`).
-/

namespace QCertBench.STABTOGRAPH

universe u

theorem statement : Statement.{u} :=
  ⟨localSymplectic, binaryReduction, theorem1, graphBasisStates, proposition4⟩

end QCertBench.STABTOGRAPH
