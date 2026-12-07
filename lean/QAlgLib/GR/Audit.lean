import QAlgLib.GR.Main

/-!
# GR: audit

Prints the axioms of the main theorem and, apart, of the item's own derivation `rounding_error`,
which is not a claim of the source. Expected for both: `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms QAlgLib.GR.statement
#print axioms QAlgLib.GR.rounding_error
