import QAlgLib.KITAEVCHAIN.Main
import QAlgLib.KITAEVCHAIN.Sanity

/-!
# KITAEVCHAIN: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.KITAEVCHAIN.statement
#print axioms QAlgLib.KITAEVCHAIN.framework
#print axioms QAlgLib.KITAEVCHAIN.gluing
#print axioms QAlgLib.KITAEVCHAIN.latticePiece
#print axioms QAlgLib.KITAEVCHAIN.transport
#print axioms QAlgLib.KITAEVCHAIN.idleWires
#print axioms QAlgLib.KITAEVCHAIN.nonzeroOutput
#print axioms QAlgLib.KITAEVCHAIN.decomposition
