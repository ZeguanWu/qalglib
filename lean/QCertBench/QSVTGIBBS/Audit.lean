import QCertBench.QSVTGIBBS.Main
import QCertBench.QSVTGIBBS.Sanity

/-!
# QSVTGIBBS: audit

Prints the axioms of the main theorem `statement2` (the target, second reading), of the first
statement `statement`, and of the QG-1 counterexample. Expected: `propext`, `Classical.choice`,
`Quot.sound`.
-/

#print axioms QCertBench.QSVTGIBBS.statement2
#print axioms QCertBench.QSVTGIBBS.statement
#print axioms QCertBench.QSVTGIBBS.Sanity.printed_false
