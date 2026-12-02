import QCertBench.KITAEVCHAIN.Main
import QCertBench.KITAEVCHAIN.Sanity

/-!
# KITAEVCHAIN: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.KITAEVCHAIN.statement
#print axioms QCertBench.KITAEVCHAIN.framework
#print axioms QCertBench.KITAEVCHAIN.gluing
#print axioms QCertBench.KITAEVCHAIN.latticePiece
#print axioms QCertBench.KITAEVCHAIN.transport
#print axioms QCertBench.KITAEVCHAIN.idleWires
#print axioms QCertBench.KITAEVCHAIN.nonzeroOutput
#print axioms QCertBench.KITAEVCHAIN.decomposition
