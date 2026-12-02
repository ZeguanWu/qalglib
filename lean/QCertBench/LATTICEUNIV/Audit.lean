import QCertBench.LATTICEUNIV.Main
import QCertBench.LATTICEUNIV.Sanity

/-!
# LATTICEUNIV: axiom audit

Prints the axioms of the main theorem, of its parts, and of the checks in `Sanity.lean`. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.LATTICEUNIV.statement
#print axioms QCertBench.LATTICEUNIV.hexToTri
#print axioms QCertBench.LATTICEUNIV.triToKagome
#print axioms QCertBench.LATTICEUNIV.kagomeToSquare
#print axioms QCertBench.LATTICEUNIV.hexToSquare
#print axioms QCertBench.LATTICEUNIV.triToSquare
#print axioms QCertBench.LATTICEUNIV.density
#print axioms QCertBench.LATTICEUNIV.theorem2FromSquare
#print axioms QCertBench.LATTICEUNIV.theorem11FromSquare
#print axioms QCertBench.LATTICEUNIV.Sanity.families_states
#print axioms QCertBench.LATTICEUNIV.Sanity.zeros_polyCircuit
#print axioms QCertBench.LATTICEUNIV.Sanity.allVectors_effUniversal
#print axioms QCertBench.LATTICEUNIV.Sanity.empty_not_effUniversal
#print axioms QCertBench.LATTICEUNIV.Sanity.pauliLOCC_self
