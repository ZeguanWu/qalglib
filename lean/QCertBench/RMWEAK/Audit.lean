import QCertBench.RMWEAK.Main
import QCertBench.RMWEAK.Sanity

/-!
# RMWEAK: axiom audit

Prints the axioms of the main theorem, of its four claims, of the route lemmas and of the checks
in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md,
hard rule 2).
-/

#print axioms QCertBench.RMWEAK.statement
#print axioms QCertBench.RMWEAK.coherence_claim
#print axioms QCertBench.RMWEAK.fidelity_claim
#print axioms QCertBench.RMWEAK.traceDistance_claim
#print axioms QCertBench.RMWEAK.angleBound_claim
#print axioms QCertBench.RMWEAK.coherence_bound
#print axioms QCertBench.RMWEAK.fidelity_bound
#print axioms QCertBench.RMWEAK.traceDistance_bound
#print axioms QCertBench.RMWEAK.coh_le_filt
#print axioms QCertBench.RMWEAK.pop_method_step
#print axioms QCertBench.RMWEAK.coh_method_step
#print axioms QCertBench.RMWEAK.pop_step
#print axioms QCertBench.RMWEAK.coh_step
#print axioms QCertBench.RMWEAK.norm_app_le_trace
#print axioms QCertBench.RMWEAK.traceDist_le_pop_coh
#print axioms QCertBench.RMWEAK.traceNorm_outer_le
#print axioms QCertBench.RMWEAK.angle_bound
#print axioms QCertBench.RMWEAK.sin_le_norm_sub
#print axioms QCertBench.RMWEAK.Seq.coh_rec
#print axioms QCertBench.RMWEAK.Seq.pop_rec
#print axioms QCertBench.RMWEAK.Seq.prod_one_add_le
#print axioms QCertBench.RMWEAK.Seq.one_sub_sum_le_prod
#print axioms QCertBench.RMWEAK.Seq.sum_mul_filt_le
#print axioms QCertBench.RMWEAK.Seq.filt_eq_sum
#print axioms QCertBench.RMWEAK.Sanity.setting_pinch
#print axioms QCertBench.RMWEAK.Sanity.setting_const
#print axioms QCertBench.RMWEAK.Sanity.setting_rot
#print axioms QCertBench.RMWEAK.Sanity.pop_rot
#print axioms QCertBench.RMWEAK.Sanity.angle_hyps_const
#print axioms QCertBench.RMWEAK.Sanity.angle_hyps_rot
