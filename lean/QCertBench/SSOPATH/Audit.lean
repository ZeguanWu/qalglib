import QCertBench.SSOPATH.Main
import QCertBench.SSOPATH.Sanity

/-!
# SSOPATH: axiom audit

Each main result must depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.SSOPATH.statement
#print axioms QCertBench.SSOPATH.generalPath
#print axioms QCertBench.SSOPATH.posPath
#print axioms QCertBench.SSOPATH.pathFacts_of
#print axioms QCertBench.SSOPATH.hasDerivAt_xs
#print axioms QCertBench.SSOPATH.continuousAt_xdot
#print axioms QCertBench.SSOPATH.norm_Gmat_le
#print axioms QCertBench.SSOPATH.norm_Gpos_le
#print axioms QCertBench.SSOPATH.PathFacts.integral_rateV_le
#print axioms QCertBench.SSOPATH.PathFacts.integral_step_le
#print axioms QCertBench.SSOPATH.Sanity.generalPath_hyps
#print axioms QCertBench.SSOPATH.Sanity.posPath_hyps
#print axioms QCertBench.SSOPATH.Sanity.indefinite_hyps
#print axioms QCertBench.SSOPATH.Sanity.Amat_eq_sub
#print axioms QCertBench.SSOPATH.Sanity.Af_eq_sub
