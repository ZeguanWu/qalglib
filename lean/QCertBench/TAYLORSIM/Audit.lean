import QCertBench.TAYLORSIM.Main
import QCertBench.TAYLORSIM.Sanity

/-!
# TAYLORSIM: axiom audit

Prints the axioms of the main theorem and of the results it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.TAYLORSIM.statement
#print axioms QCertBench.TAYLORSIM.oracleForm
#print axioms QCertBench.TAYLORSIM.expansion
#print axioms QCertBench.TAYLORSIM.eq19
#print axioms QCertBench.TAYLORSIM.simulation
#print axioms QCertBench.TAYLORSIM.orderBound
#print axioms QCertBench.TAYLORSIM.queryBound
#print axioms QCertBench.TAYLORSIM.qubitBound
#print axioms QCertBench.TAYLORSIM.seg_error
#print axioms QCertBench.TAYLORSIM.block_wOp
#print axioms QCertBench.TAYLORSIM.blockDiag_selProg
#print axioms QCertBench.TAYLORSIM.foldl_error
#print axioms QCertBench.TAYLORSIM.traceNorm_segChannel_le
#print axioms QCertBench.TAYLORSIM.norm_evol_sub_taylor
#print axioms QCertBench.TAYLORSIM.Sanity.hypotheses_hold
#print axioms QCertBench.TAYLORSIM.Sanity.tiny_time
#print axioms QCertBench.TAYLORSIM.Sanity.time_zero
#print axioms QCertBench.TAYLORSIM.Sanity.ancillas_one
