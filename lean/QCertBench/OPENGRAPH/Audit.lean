import QCertBench.OPENGRAPH.Main
import QCertBench.OPENGRAPH.Sanity

/-!
# OPENGRAPH: axiom audit

Prints the axioms the main theorem depends on, then those of its parts. Accepted code may use only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.OPENGRAPH.statement

#print axioms QCertBench.OPENGRAPH.oddNeighbourhood
#print axioms QCertBench.OPENGRAPH.planeBases
#print axioms QCertBench.OPENGRAPH.planeObservables
#print axioms QCertBench.OPENGRAPH.xyPlane
#print axioms QCertBench.OPENGRAPH.planeAngles
#print axioms QCertBench.OPENGRAPH.entanglingMap
#print axioms QCertBench.OPENGRAPH.stabilizerEq1
#print axioms QCertBench.OPENGRAPH.underlyingOpenGraph
#print axioms QCertBench.OPENGRAPH.openGraphPatterns

#print axioms QCertBench.OPENGRAPH.corrOp_entPrep
#print axioms QCertBench.OPENGRAPH.eq1_fails_on_input
