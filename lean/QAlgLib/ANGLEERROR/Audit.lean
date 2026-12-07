import QAlgLib.ANGLEERROR.Main
import QAlgLib.ANGLEERROR.Sanity

/-!
# ANGLEERROR: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.ANGLEERROR.statement
#print axioms QAlgLib.ANGLEERROR.errorStep
#print axioms QAlgLib.ANGLEERROR.errorLadder
#print axioms QAlgLib.ANGLEERROR.protocol
#print axioms QAlgLib.ANGLEERROR.symmetric
#print axioms QAlgLib.ANGLEERROR.eigenphases
#print axioms QAlgLib.ANGLEERROR.errStep_eq_ugL
#print axioms QAlgLib.ANGLEERROR.errLegs
#print axioms QAlgLib.ANGLEERROR.leg1
#print axioms QAlgLib.ANGLEERROR.leg2
#print axioms QAlgLib.ANGLEERROR.exists_phaseBasis
