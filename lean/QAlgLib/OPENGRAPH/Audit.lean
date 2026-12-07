import QAlgLib.OPENGRAPH.Main
import QAlgLib.OPENGRAPH.Sanity

/-!
# OPENGRAPH: axiom audit

Prints the axioms the main theorem depends on, then those of its parts. Accepted code may use only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.OPENGRAPH.statement

#print axioms QAlgLib.OPENGRAPH.oddNeighbourhood
#print axioms QAlgLib.OPENGRAPH.planeBases
#print axioms QAlgLib.OPENGRAPH.planeObservables
#print axioms QAlgLib.OPENGRAPH.xyPlane
#print axioms QAlgLib.OPENGRAPH.planeAngles
#print axioms QAlgLib.OPENGRAPH.entanglingMap
#print axioms QAlgLib.OPENGRAPH.stabilizerEq1
#print axioms QAlgLib.OPENGRAPH.underlyingOpenGraph
#print axioms QAlgLib.OPENGRAPH.openGraphPatterns

#print axioms QAlgLib.OPENGRAPH.corrOp_entPrep
#print axioms QAlgLib.OPENGRAPH.eq1_fails_on_input
