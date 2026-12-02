import QCertBench.BBSTATEPREP.Reduce
import QCertBench.BBSTATEPREP.Distance
import QCertBench.BBSTATEPREP.Cost

/-!
# BBSTATEPREP: main theorem

`statement` is the theorem of item `BBSTATEPREP`: the conjunction of the claims of
`QCertBench.BBSTATEPREP.Statement`, proved in `QCertBench.BBSTATEPREP.Pieces` (`Oracle`),
`QCertBench.BBSTATEPREP.Reduce` (`ReduceToAA`), `QCertBench.BBSTATEPREP.Amplify` (`Prepare`,
`Amplify`, `Success`), `QCertBench.BBSTATEPREP.Distance` (`Distance`) and
`QCertBench.BBSTATEPREP.Cost` (`Cost`).
-/

namespace QCertBench.BBSTATEPREP

theorem statement : Statement :=
  ⟨oracle, prepare, reduceToAA, amplify, success, distance, cost_claim⟩

end QCertBench.BBSTATEPREP
