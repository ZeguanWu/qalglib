import QAlgLib.TROTTERORDER.Main
import QAlgLib.TROTTERORDER.Sanity

/-!
# TROTTERORDER: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.TROTTERORDER.statement
#print axioms QAlgLib.TROTTERORDER.theorem8
#print axioms QAlgLib.TROTTERORDER.theorem9
#print axioms QAlgLib.TROTTERORDER.orderConditions
#print axioms QAlgLib.TROTTERORDER.orderConditions_of
#print axioms QAlgLib.TROTTERORDER.additive_form
#print axioms QAlgLib.TROTTERORDER.exponentiated_form
#print axioms QAlgLib.TROTTERORDER.multiplicative_form
#print axioms QAlgLib.TROTTERORDER.hasDerivAt_lprod_left
#print axioms QAlgLib.TROTTERORDER.hasDerivAt_lprod_right
#print axioms QAlgLib.TROTTERORDER.isOrder_iff_R
#print axioms QAlgLib.TROTTERORDER.Sanity.theorem9_hyps
#print axioms QAlgLib.TROTTERORDER.Sanity.oneFactor
#print axioms QAlgLib.TROTTERORDER.Sanity.noStage
