import QAlgLib.QSVTGIBBS.Main
import QAlgLib.QSVTGIBBS.Sanity

/-!
# QSVTGIBBS: audit

Prints the axioms of the main theorem `statement2` (the target, second reading), of the first
statement `statement`, and of the QG-1 counterexample. Expected: `propext`, `Classical.choice`,
`Quot.sound`.
-/

#print axioms QAlgLib.QSVTGIBBS.statement2
#print axioms QAlgLib.QSVTGIBBS.statement
#print axioms QAlgLib.QSVTGIBBS.Sanity.printed_false
