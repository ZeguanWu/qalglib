import QAlgLib.STABTOGRAPH.Reduce

/-!
# STABTOGRAPH: the main theorem

`QAlgLib.STABTOGRAPH.statement : Statement`, assembled from `Binary` (`LocalSymplectic`,
`BinaryReduction`) and `Reduce` (`Theorem1`, `GraphBasisStates`, `Proposition4`).
-/

namespace QAlgLib.STABTOGRAPH

universe u

theorem statement : Statement.{u} :=
  ⟨localSymplectic, binaryReduction, theorem1, graphBasisStates, proposition4⟩

end QAlgLib.STABTOGRAPH
