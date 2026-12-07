import QAlgLib.OUTCOME.Main
import QAlgLib.OUTCOME.Sanity

/-!
# OUTCOME: axiom audit

Prints the axioms of the main theorem, of its parts, of the lemmas later items can reuse, and of
the checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.OUTCOME.statement
#print axioms QAlgLib.OUTCOME.measuredNorm_claim
#print axioms QAlgLib.OUTCOME.measurementBound_claim
#print axioms QAlgLib.OUTCOME.projectorFormula_claim
#print axioms QAlgLib.OUTCOME.pureStates_claim
#print axioms QAlgLib.OUTCOME.sum_norm_hsInner_le
#print axioms QAlgLib.OUTCOME.tvDist_le_traceDist
#print axioms QAlgLib.OUTCOME.tvDist_two
#print axioms QAlgLib.OUTCOME.exists_projective_tvDist_eq
#print axioms QAlgLib.OUTCOME.trace_mul_sub_le
#print axioms QAlgLib.OUTCOME.exists_projector_trace_eq
#print axioms QAlgLib.OUTCOME.traceDist_ketbra
#print axioms QAlgLib.OUTCOME.traceDist_ketbra_le
#print axioms QAlgLib.OUTCOME.tvDist_ketbra_le
#print axioms QAlgLib.OUTCOME.tvDist_sq_le
#print axioms QAlgLib.OUTCOME.measurement_hyps
#print axioms QAlgLib.OUTCOME.density_hyps
#print axioms QAlgLib.OUTCOME.projector_hyps
#print axioms QAlgLib.OUTCOME.pure_hyps
#print axioms QAlgLib.OUTCOME.outcomeProb_compBasis
#print axioms QAlgLib.OUTCOME.tvDist_compBasis
#print axioms QAlgLib.OUTCOME.identical
#print axioms QAlgLib.OUTCOME.orthogonal
#print axioms QAlgLib.OUTCOME.qubit
