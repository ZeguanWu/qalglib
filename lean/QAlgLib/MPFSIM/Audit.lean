import QAlgLib.MPFSIM.Main
import QAlgLib.MPFSIM.Sanity

/-!
# MPFSIM: axiom audit

Each line must print `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms QAlgLib.MPFSIM.statement
#print axioms QAlgLib.MPFSIM.eq13
#print axioms QAlgLib.MPFSIM.eq14
#print axioms QAlgLib.MPFSIM.eq15
#print axioms QAlgLib.MPFSIM.eq16
#print axioms QAlgLib.MPFSIM.simulation
#print axioms QAlgLib.MPFSIM.Sanity.hypotheses_hold
#print axioms QAlgLib.MPFSIM.Sanity.taylorOrder_single
#print axioms QAlgLib.MPFSIM.Sanity.orderConditions_exist
