import QAlgLib.CAUCHY.Main
import QAlgLib.CAUCHY.Sanity

/-!
# CAUCHY: axiom audit

Prints the axioms the main theorem depends on, then those of the lemmas later items use and of the
sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.CAUCHY.statement

#print axioms QAlgLib.CAUCHY.grid_core
#print axioms QAlgLib.CAUCHY.pathIntegral_homotopic
#print axioms QAlgLib.CAUCHY.pathIntegral_loopHomotopic
#print axioms QAlgLib.CAUCHY.pathIntegral_nullHomotopic
#print axioms QAlgLib.CAUCHY.nullHomotopic_of_star
#print axioms QAlgLib.CAUCHY.pathIntegral_halfDisc
#print axioms QAlgLib.CAUCHY.pathIntegral_sub_inv
#print axioms QAlgLib.CAUCHY.resolvent_eq
#print axioms QAlgLib.CAUCHY.hermFun_apply
#print axioms QAlgLib.CAUCHY.hermFun_mul
#print axioms QAlgLib.CAUCHY.residueForm_apply

#print axioms QAlgLib.CAUCHY.isPiecewiseC1_circle
#print axioms QAlgLib.CAUCHY.pathIntegral_circle
#print axioms QAlgLib.CAUCHY.nullHomotopic_circle
#print axioms QAlgLib.CAUCHY.windingNumber_circle
#print axioms QAlgLib.CAUCHY.hermFun_one
#print axioms QAlgLib.CAUCHY.hermFun_id
#print axioms QAlgLib.CAUCHY.resolvent_hypotheses_hold
#print axioms QAlgLib.CAUCHY.contour_only_not_enough
#print axioms QAlgLib.CAUCHY.homotopic_example
#print axioms QAlgLib.CAUCHY.EntrywiseAnalyticOn.of_differentiableOn
#print axioms QAlgLib.CAUCHY.matrixPathIntegral_eq_integral
#print axioms QAlgLib.CAUCHY.all23_integrand
#print axioms QAlgLib.CAUCHY.all23_S3
#print axioms QAlgLib.CAUCHY.circle_one
#print axioms QAlgLib.CAUCHY.circle_id
#print axioms QAlgLib.CAUCHY.residue_idempotent
#print axioms QAlgLib.CAUCHY.hermFun_eq_cfc
