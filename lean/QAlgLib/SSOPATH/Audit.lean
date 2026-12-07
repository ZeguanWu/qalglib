import QAlgLib.SSOPATH.Main
import QAlgLib.SSOPATH.Sanity

/-!
# SSOPATH: axiom audit

Each main result must depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.SSOPATH.statement
#print axioms QAlgLib.SSOPATH.generalPath
#print axioms QAlgLib.SSOPATH.posPath
#print axioms QAlgLib.SSOPATH.pathFacts_of
#print axioms QAlgLib.SSOPATH.hasDerivAt_xs
#print axioms QAlgLib.SSOPATH.continuousAt_xdot
#print axioms QAlgLib.SSOPATH.norm_Gmat_le
#print axioms QAlgLib.SSOPATH.norm_Gpos_le
#print axioms QAlgLib.SSOPATH.PathFacts.integral_rateV_le
#print axioms QAlgLib.SSOPATH.PathFacts.integral_step_le
#print axioms QAlgLib.SSOPATH.Sanity.generalPath_hyps
#print axioms QAlgLib.SSOPATH.Sanity.posPath_hyps
#print axioms QAlgLib.SSOPATH.Sanity.indefinite_hyps
#print axioms QAlgLib.SSOPATH.Sanity.Amat_eq_sub
#print axioms QAlgLib.SSOPATH.Sanity.Af_eq_sub
