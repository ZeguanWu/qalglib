import QAlgLib.BBSTATEPREP.Reduce
import QAlgLib.BBSTATEPREP.Distance
import QAlgLib.BBSTATEPREP.Cost

/-!
# BBSTATEPREP: main theorem

`statement` is the theorem of item `BBSTATEPREP`: the conjunction of the claims of
`QAlgLib.BBSTATEPREP.Statement`, proved in `QAlgLib.BBSTATEPREP.Pieces` (`Oracle`),
`QAlgLib.BBSTATEPREP.Reduce` (`ReduceToAA`), `QAlgLib.BBSTATEPREP.Amplify` (`Prepare`,
`Amplify`, `Success`), `QAlgLib.BBSTATEPREP.Distance` (`Distance`) and
`QAlgLib.BBSTATEPREP.Cost` (`Cost`).
-/

namespace QAlgLib.BBSTATEPREP

theorem statement : Statement :=
  ⟨oracle, prepare, reduceToAA, amplify, success, distance, cost_claim⟩

end QAlgLib.BBSTATEPREP
