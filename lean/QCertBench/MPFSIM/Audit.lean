import QCertBench.MPFSIM.Main
import QCertBench.MPFSIM.Sanity

/-!
# MPFSIM: axiom audit

Each line must print `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms QCertBench.MPFSIM.statement
#print axioms QCertBench.MPFSIM.eq13
#print axioms QCertBench.MPFSIM.eq14
#print axioms QCertBench.MPFSIM.eq15
#print axioms QCertBench.MPFSIM.eq16
#print axioms QCertBench.MPFSIM.simulation
#print axioms QCertBench.MPFSIM.Sanity.hypotheses_hold
#print axioms QCertBench.MPFSIM.Sanity.taylorOrder_single
#print axioms QCertBench.MPFSIM.Sanity.orderConditions_exist
