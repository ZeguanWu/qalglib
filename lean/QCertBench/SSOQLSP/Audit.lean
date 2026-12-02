import QCertBench.SSOQLSP.Main
import QCertBench.SSOQLSP.Sanity

/-!
# SSOQLSP: axiom audit

Each main result must depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.SSOQLSP.statement
#print axioms QCertBench.SSOQLSP.programFacts
#print axioms QCertBench.SSOQLSP.steps
#print axioms QCertBench.SSOQLSP.algorithm1
#print axioms QCertBench.SSOQLSP.algorithm2
#print axioms QCertBench.SSOQLSP.algorithm1Pos
#print axioms QCertBench.SSOQLSP.algorithm2Pos
#print axioms QCertBench.SSOQLSP.method1
#print axioms QCertBench.SSOQLSP.method2
#print axioms QCertBench.SSOQLSP.traceNorm_trA_le
#print axioms QCertBench.SSOQLSP.integral_conj_evolFin
#print axioms QCertBench.SSOQLSP.Sanity.programFacts_hyps
#print axioms QCertBench.SSOQLSP.Sanity.algorithm_hyps
#print axioms QCertBench.SSOQLSP.Sanity.schedule_only
