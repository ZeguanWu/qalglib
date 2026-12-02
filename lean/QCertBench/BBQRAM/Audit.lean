import QCertBench.BBQRAM.Main
import QCertBench.BBQRAM.Sanity
import QCertBench.BBQRAM.Sanity2

/-!
# BBQRAM: axiom audit

The main theorem and each claim depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.BBQRAM.statement
#print axioms QCertBench.BBQRAM.encodingU_claim
#print axioms QCertBench.BBQRAM.unitary_claim
#print axioms QCertBench.BBQRAM.qramMap_claim
#print axioms QCertBench.BBQRAM.steps_claim
#print axioms QCertBench.BBQRAM.routing_claim
#print axioms QCertBench.BBQRAM.routedState_claim
#print axioms QCertBench.BBQRAM.activeSwitches_claim
#print axioms QCertBench.BBQRAM.entangle_claim
#print axioms QCertBench.BBQRAM.conventional_claim
#print axioms QCertBench.BBQRAM.queryInterface_claim
#print axioms QCertBench.BBQRAM.Sanity.call_superposed
#print axioms QCertBench.BBQRAM.Sanity.empty_fails
#print axioms QCertBench.BBQRAM.Sanity2.fig2_route
#print axioms QCertBench.BBQRAM.Sanity2.bb_active_two
