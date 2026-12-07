import QAlgLib.SCHROD.Main
import QAlgLib.SCHROD.Sanity

/-! Prints the axioms of the main theorem and the sanity theorems (AGENTS.md §3 step 4).
Expected: `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms QAlgLib.SCHROD.statement
#print axioms QAlgLib.SCHROD.projection_holds
#print axioms QAlgLib.SCHROD.counterexample_holds
#print axioms QAlgLib.SCHROD.eigenbasis_exists
#print axioms QAlgLib.SCHROD.evenSol_eigenvector
