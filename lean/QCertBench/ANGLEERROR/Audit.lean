import QCertBench.ANGLEERROR.Main
import QCertBench.ANGLEERROR.Sanity

/-!
# ANGLEERROR: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.ANGLEERROR.statement
#print axioms QCertBench.ANGLEERROR.errorStep
#print axioms QCertBench.ANGLEERROR.errorLadder
#print axioms QCertBench.ANGLEERROR.protocol
#print axioms QCertBench.ANGLEERROR.symmetric
#print axioms QCertBench.ANGLEERROR.eigenphases
#print axioms QCertBench.ANGLEERROR.errStep_eq_ugL
#print axioms QCertBench.ANGLEERROR.errLegs
#print axioms QCertBench.ANGLEERROR.leg1
#print axioms QCertBench.ANGLEERROR.leg2
#print axioms QCertBench.ANGLEERROR.exists_phaseBasis
