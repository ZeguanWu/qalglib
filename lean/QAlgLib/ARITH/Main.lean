import QAlgLib.ARITH.Construction

/-!
# ARITH: main theorem

`statement` is the theorem of item `ARITH`: the conjunction of the claims of
`QAlgLib.ARITH.Statement`, proved in `QAlgLib.ARITH.Basic` (`ToffoliGate`) and
`QAlgLib.ARITH.Construction` (`ReversibleSimulation`, with `C = 3`).
-/

namespace QAlgLib.ARITH

theorem statement : Statement :=
  ⟨toffoli_gate, reversible_simulation⟩

end QAlgLib.ARITH
