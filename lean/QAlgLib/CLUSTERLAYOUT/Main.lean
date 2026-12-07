import QAlgLib.CLUSTERLAYOUT.Layout
import QAlgLib.CLUSTERGATES.Main
import QAlgLib.CLUSTER2DUNIV.Main

/-!
# CLUSTERLAYOUT: the main theorem

`QAlgLib.CLUSTERLAYOUT.statement : Statement`, from `statement_of` (`Layout`) with the accepted
theorems of items CLUSTERGATES (the CNOT and rotation gadgets) and CLUSTER2DUNIV (concatenation,
gates side by side, removal of redundant qubits, propagation of byproducts).
-/

namespace QAlgLib.CLUSTERLAYOUT

/-- **The main theorem.** -/
theorem statement : Statement :=
  statement_of CLUSTERGATES.statement CLUSTER2DUNIV.statement

end QAlgLib.CLUSTERLAYOUT
