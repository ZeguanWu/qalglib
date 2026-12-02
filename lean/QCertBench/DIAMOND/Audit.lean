import QCertBench.DIAMOND.Main
import QCertBench.DIAMOND.Sanity

/-!
# DIAMOND: axiom audit

The main theorem and the route lemmas later items may reuse. Each must list only `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md rule 2).
-/

#print axioms QCertBench.DIAMOND.statement
#print axioms QCertBench.DIAMOND.traceNorm_add_le
#print axioms QCertBench.DIAMOND.traceNorm_isometry_mul_mul
#print axioms QCertBench.DIAMOND.isGreatest_inducedTraceNorm
#print axioms QCertBench.DIAMOND.traceNorm_tensorId_le
#print axioms QCertBench.DIAMOND.traceNorm_tensorId_channel_le
#print axioms QCertBench.DIAMOND.diamondNorm_add_le
#print axioms QCertBench.DIAMOND.diamondNorm_chain_sub_le
#print axioms QCertBench.DIAMOND.diamondDist_le_one
#print axioms QCertBench.DIAMOND.traceNorm_pinch
#print axioms QCertBench.DIAMOND.exists_pure_ge
