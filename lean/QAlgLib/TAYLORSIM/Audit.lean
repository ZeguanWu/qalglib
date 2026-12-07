import QAlgLib.TAYLORSIM.Main
import QAlgLib.TAYLORSIM.Sanity

/-!
# TAYLORSIM: axiom audit

Prints the axioms of the main theorem and of the results it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.TAYLORSIM.statement
#print axioms QAlgLib.TAYLORSIM.oracleForm
#print axioms QAlgLib.TAYLORSIM.expansion
#print axioms QAlgLib.TAYLORSIM.eq19
#print axioms QAlgLib.TAYLORSIM.simulation
#print axioms QAlgLib.TAYLORSIM.orderBound
#print axioms QAlgLib.TAYLORSIM.queryBound
#print axioms QAlgLib.TAYLORSIM.qubitBound
#print axioms QAlgLib.TAYLORSIM.seg_error
#print axioms QAlgLib.TAYLORSIM.block_wOp
#print axioms QAlgLib.TAYLORSIM.blockDiag_selProg
#print axioms QAlgLib.TAYLORSIM.foldl_error
#print axioms QAlgLib.TAYLORSIM.traceNorm_segChannel_le
#print axioms QAlgLib.TAYLORSIM.norm_evol_sub_taylor
#print axioms QAlgLib.TAYLORSIM.Sanity.hypotheses_hold
#print axioms QAlgLib.TAYLORSIM.Sanity.tiny_time
#print axioms QAlgLib.TAYLORSIM.Sanity.time_zero
#print axioms QAlgLib.TAYLORSIM.Sanity.ancillas_one
