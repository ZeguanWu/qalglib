import QAlgLib.DIAMOND.Main
import QAlgLib.DIAMOND.Sanity

/-!
# DIAMOND: axiom audit

The main theorem and the route lemmas later items may reuse. Each must list only `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md rule 2).
-/

#print axioms QAlgLib.DIAMOND.statement
#print axioms QAlgLib.DIAMOND.traceNorm_add_le
#print axioms QAlgLib.DIAMOND.traceNorm_isometry_mul_mul
#print axioms QAlgLib.DIAMOND.isGreatest_inducedTraceNorm
#print axioms QAlgLib.DIAMOND.traceNorm_tensorId_le
#print axioms QAlgLib.DIAMOND.traceNorm_tensorId_channel_le
#print axioms QAlgLib.DIAMOND.diamondNorm_add_le
#print axioms QAlgLib.DIAMOND.diamondNorm_chain_sub_le
#print axioms QAlgLib.DIAMOND.diamondDist_le_one
#print axioms QAlgLib.DIAMOND.traceNorm_pinch
#print axioms QAlgLib.DIAMOND.exists_pure_ge
