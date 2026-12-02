import QCertBench.ARITH.Construction

/-!
# ARITH: main theorem

`statement` is the theorem of item `ARITH`: the conjunction of the claims of
`QCertBench.ARITH.Statement`, proved in `QCertBench.ARITH.Basic` (`ToffoliGate`) and
`QCertBench.ARITH.Construction` (`ReversibleSimulation`, with `C = 3`).
-/

namespace QCertBench.ARITH

theorem statement : Statement :=
  ⟨toffoli_gate, reversible_simulation⟩

end QCertBench.ARITH
