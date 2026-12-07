import QAlgLib.COMPACTIFY.Main
import QAlgLib.COMPACTIFY.Sanity

/-!
# COMPACTIFY: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.COMPACTIFY.statement
#print axioms QAlgLib.COMPACTIFY.propagation
#print axioms QAlgLib.COMPACTIFY.procedure
#print axioms QAlgLib.COMPACTIFY.compactify
#print axioms QAlgLib.COMPACTIFY.equivalence
#print axioms QAlgLib.COMPACTIFY.rzzCCS
#print axioms QAlgLib.COMPACTIFY.counts
#print axioms QAlgLib.COMPACTIFY.printed_S28_false
#print axioms QAlgLib.COMPACTIFY.printed_S29_false
#print axioms QAlgLib.COMPACTIFY.realizes_transfer
#print axioms QAlgLib.COMPACTIFY.steps
#print axioms QAlgLib.COMPACTIFY.flat_x
#print axioms QAlgLib.COMPACTIFY.flat_z
