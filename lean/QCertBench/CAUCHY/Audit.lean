import QCertBench.CAUCHY.Main
import QCertBench.CAUCHY.Sanity

/-!
# CAUCHY: axiom audit

Prints the axioms the main theorem depends on, then those of the lemmas later items use and of the
sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.CAUCHY.statement

#print axioms QCertBench.CAUCHY.grid_core
#print axioms QCertBench.CAUCHY.pathIntegral_homotopic
#print axioms QCertBench.CAUCHY.pathIntegral_loopHomotopic
#print axioms QCertBench.CAUCHY.pathIntegral_nullHomotopic
#print axioms QCertBench.CAUCHY.nullHomotopic_of_star
#print axioms QCertBench.CAUCHY.pathIntegral_halfDisc
#print axioms QCertBench.CAUCHY.pathIntegral_sub_inv
#print axioms QCertBench.CAUCHY.resolvent_eq
#print axioms QCertBench.CAUCHY.hermFun_apply
#print axioms QCertBench.CAUCHY.hermFun_mul
#print axioms QCertBench.CAUCHY.residueForm_apply

#print axioms QCertBench.CAUCHY.isPiecewiseC1_circle
#print axioms QCertBench.CAUCHY.pathIntegral_circle
#print axioms QCertBench.CAUCHY.nullHomotopic_circle
#print axioms QCertBench.CAUCHY.windingNumber_circle
#print axioms QCertBench.CAUCHY.hermFun_one
#print axioms QCertBench.CAUCHY.hermFun_id
#print axioms QCertBench.CAUCHY.resolvent_hypotheses_hold
#print axioms QCertBench.CAUCHY.contour_only_not_enough
#print axioms QCertBench.CAUCHY.homotopic_example
#print axioms QCertBench.CAUCHY.EntrywiseAnalyticOn.of_differentiableOn
#print axioms QCertBench.CAUCHY.matrixPathIntegral_eq_integral
#print axioms QCertBench.CAUCHY.all23_integrand
#print axioms QCertBench.CAUCHY.all23_S3
#print axioms QCertBench.CAUCHY.circle_one
#print axioms QCertBench.CAUCHY.circle_id
#print axioms QCertBench.CAUCHY.residue_idempotent
#print axioms QCertBench.CAUCHY.hermFun_eq_cfc
