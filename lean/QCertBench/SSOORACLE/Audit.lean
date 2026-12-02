import QCertBench.SSOORACLE.Main
import QCertBench.SSOORACLE.Sanity

/-!
# SSOORACLE: axiom audit

Each main result must depend only on `propext`, `Classical.choice` and `Quot.sound`: the frozen
`Statement.lean` (`statement`, with `controlledSelect` from part 2 and `startProgram`), and part 1's
`StatementWalk.lean` (`statementWalk`).
-/

#print axioms QCertBench.SSOORACLE.statement
#print axioms QCertBench.SSOORACLE.controlledSelect
#print axioms QCertBench.SSOORACLE.statementWalk
#print axioms QCertBench.SSOORACLE.walkOperators
#print axioms QCertBench.SSOORACLE.startProgram
#print axioms QCertBench.SSOORACLE.Sanity.hyps
#print axioms QCertBench.SSOORACLE.Sanity.oracle_hyps
#print axioms QCertBench.SSOORACLE.Sanity.arith_hyps
