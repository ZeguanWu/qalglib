import QCertBench.OUTCOME.Main
import QCertBench.OUTCOME.Sanity

/-!
# OUTCOME: axiom audit

Prints the axioms of the main theorem, of its parts, of the lemmas later items can reuse, and of
the checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.OUTCOME.statement
#print axioms QCertBench.OUTCOME.measuredNorm_claim
#print axioms QCertBench.OUTCOME.measurementBound_claim
#print axioms QCertBench.OUTCOME.projectorFormula_claim
#print axioms QCertBench.OUTCOME.pureStates_claim
#print axioms QCertBench.OUTCOME.sum_norm_hsInner_le
#print axioms QCertBench.OUTCOME.tvDist_le_traceDist
#print axioms QCertBench.OUTCOME.tvDist_two
#print axioms QCertBench.OUTCOME.exists_projective_tvDist_eq
#print axioms QCertBench.OUTCOME.trace_mul_sub_le
#print axioms QCertBench.OUTCOME.exists_projector_trace_eq
#print axioms QCertBench.OUTCOME.traceDist_ketbra
#print axioms QCertBench.OUTCOME.traceDist_ketbra_le
#print axioms QCertBench.OUTCOME.tvDist_ketbra_le
#print axioms QCertBench.OUTCOME.tvDist_sq_le
#print axioms QCertBench.OUTCOME.measurement_hyps
#print axioms QCertBench.OUTCOME.density_hyps
#print axioms QCertBench.OUTCOME.projector_hyps
#print axioms QCertBench.OUTCOME.pure_hyps
#print axioms QCertBench.OUTCOME.outcomeProb_compBasis
#print axioms QCertBench.OUTCOME.tvDist_compBasis
#print axioms QCertBench.OUTCOME.identical
#print axioms QCertBench.OUTCOME.orthogonal
#print axioms QCertBench.OUTCOME.qubit
