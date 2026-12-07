import QAlgLib.RMWEAK.Main
import QAlgLib.RMWEAK.Sanity

/-!
# RMWEAK: axiom audit

Prints the axioms of the main theorem, of its four claims, of the route lemmas and of the checks
in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md,
hard rule 2).
-/

#print axioms QAlgLib.RMWEAK.statement
#print axioms QAlgLib.RMWEAK.coherence_claim
#print axioms QAlgLib.RMWEAK.fidelity_claim
#print axioms QAlgLib.RMWEAK.traceDistance_claim
#print axioms QAlgLib.RMWEAK.angleBound_claim
#print axioms QAlgLib.RMWEAK.coherence_bound
#print axioms QAlgLib.RMWEAK.fidelity_bound
#print axioms QAlgLib.RMWEAK.traceDistance_bound
#print axioms QAlgLib.RMWEAK.coh_le_filt
#print axioms QAlgLib.RMWEAK.pop_method_step
#print axioms QAlgLib.RMWEAK.coh_method_step
#print axioms QAlgLib.RMWEAK.pop_step
#print axioms QAlgLib.RMWEAK.coh_step
#print axioms QAlgLib.RMWEAK.norm_app_le_trace
#print axioms QAlgLib.RMWEAK.traceDist_le_pop_coh
#print axioms QAlgLib.RMWEAK.traceNorm_outer_le
#print axioms QAlgLib.RMWEAK.angle_bound
#print axioms QAlgLib.RMWEAK.sin_le_norm_sub
#print axioms QAlgLib.RMWEAK.Seq.coh_rec
#print axioms QAlgLib.RMWEAK.Seq.pop_rec
#print axioms QAlgLib.RMWEAK.Seq.prod_one_add_le
#print axioms QAlgLib.RMWEAK.Seq.one_sub_sum_le_prod
#print axioms QAlgLib.RMWEAK.Seq.sum_mul_filt_le
#print axioms QAlgLib.RMWEAK.Seq.filt_eq_sum
#print axioms QAlgLib.RMWEAK.Sanity.setting_pinch
#print axioms QAlgLib.RMWEAK.Sanity.setting_const
#print axioms QAlgLib.RMWEAK.Sanity.setting_rot
#print axioms QAlgLib.RMWEAK.Sanity.pop_rot
#print axioms QAlgLib.RMWEAK.Sanity.angle_hyps_const
#print axioms QAlgLib.RMWEAK.Sanity.angle_hyps_rot
