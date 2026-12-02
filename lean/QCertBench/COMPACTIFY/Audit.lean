import QCertBench.COMPACTIFY.Main
import QCertBench.COMPACTIFY.Sanity

/-!
# COMPACTIFY: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.COMPACTIFY.statement
#print axioms QCertBench.COMPACTIFY.propagation
#print axioms QCertBench.COMPACTIFY.procedure
#print axioms QCertBench.COMPACTIFY.compactify
#print axioms QCertBench.COMPACTIFY.equivalence
#print axioms QCertBench.COMPACTIFY.rzzCCS
#print axioms QCertBench.COMPACTIFY.counts
#print axioms QCertBench.COMPACTIFY.printed_S28_false
#print axioms QCertBench.COMPACTIFY.printed_S29_false
#print axioms QCertBench.COMPACTIFY.realizes_transfer
#print axioms QCertBench.COMPACTIFY.steps
#print axioms QCertBench.COMPACTIFY.flat_x
#print axioms QCertBench.COMPACTIFY.flat_z
