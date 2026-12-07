import QAlgLib.BBQRAM.Main
import QAlgLib.BBQRAM.Sanity
import QAlgLib.BBQRAM.Sanity2

/-!
# BBQRAM: axiom audit

The main theorem and each claim depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.BBQRAM.statement
#print axioms QAlgLib.BBQRAM.encodingU_claim
#print axioms QAlgLib.BBQRAM.unitary_claim
#print axioms QAlgLib.BBQRAM.qramMap_claim
#print axioms QAlgLib.BBQRAM.steps_claim
#print axioms QAlgLib.BBQRAM.routing_claim
#print axioms QAlgLib.BBQRAM.routedState_claim
#print axioms QAlgLib.BBQRAM.activeSwitches_claim
#print axioms QAlgLib.BBQRAM.entangle_claim
#print axioms QAlgLib.BBQRAM.conventional_claim
#print axioms QAlgLib.BBQRAM.queryInterface_claim
#print axioms QAlgLib.BBQRAM.Sanity.call_superposed
#print axioms QAlgLib.BBQRAM.Sanity.empty_fails
#print axioms QAlgLib.BBQRAM.Sanity2.fig2_route
#print axioms QAlgLib.BBQRAM.Sanity2.bb_active_two
