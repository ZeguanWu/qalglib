import QAlgLib.LATTICEUNIV.Main
import QAlgLib.LATTICEUNIV.Sanity

/-!
# LATTICEUNIV: axiom audit

Prints the axioms of the main theorem, of its parts, and of the checks in `Sanity.lean`. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.LATTICEUNIV.statement
#print axioms QAlgLib.LATTICEUNIV.hexToTri
#print axioms QAlgLib.LATTICEUNIV.triToKagome
#print axioms QAlgLib.LATTICEUNIV.kagomeToSquare
#print axioms QAlgLib.LATTICEUNIV.hexToSquare
#print axioms QAlgLib.LATTICEUNIV.triToSquare
#print axioms QAlgLib.LATTICEUNIV.density
#print axioms QAlgLib.LATTICEUNIV.theorem2FromSquare
#print axioms QAlgLib.LATTICEUNIV.theorem11FromSquare
#print axioms QAlgLib.LATTICEUNIV.Sanity.families_states
#print axioms QAlgLib.LATTICEUNIV.Sanity.zeros_polyCircuit
#print axioms QAlgLib.LATTICEUNIV.Sanity.allVectors_effUniversal
#print axioms QAlgLib.LATTICEUNIV.Sanity.empty_not_effUniversal
#print axioms QAlgLib.LATTICEUNIV.Sanity.pauliLOCC_self
