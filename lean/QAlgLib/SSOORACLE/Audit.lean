import QAlgLib.SSOORACLE.Main
import QAlgLib.SSOORACLE.Sanity

/-!
# SSOORACLE: axiom audit

Each main result must depend only on `propext`, `Classical.choice` and `Quot.sound`: the frozen
`Statement.lean` (`statement`, with `controlledSelect` from part 2 and `startProgram`), and part 1's
`StatementWalk.lean` (`statementWalk`).
-/

#print axioms QAlgLib.SSOORACLE.statement
#print axioms QAlgLib.SSOORACLE.controlledSelect
#print axioms QAlgLib.SSOORACLE.statementWalk
#print axioms QAlgLib.SSOORACLE.walkOperators
#print axioms QAlgLib.SSOORACLE.startProgram
#print axioms QAlgLib.SSOORACLE.Sanity.hyps
#print axioms QAlgLib.SSOORACLE.Sanity.oracle_hyps
#print axioms QAlgLib.SSOORACLE.Sanity.arith_hyps
