import QAlgLib.CASQLSP.Main
import QAlgLib.CASQLSP.Sanity

/-!
# CASQLSP: axiom audit

Each main result must depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.CASQLSP.statement
#print axioms QAlgLib.CASQLSP.theorem19
#print axioms QAlgLib.CASQLSP.repeatCost
#print axioms QAlgLib.CASQLSP.round_guarantee
#print axioms QAlgLib.CASQLSP.queries_le
#print axioms QAlgLib.CASQLSP.queries_progF
#print axioms QAlgLib.CASQLSP.round_analysis
#print axioms QAlgLib.CASQLSP.measured_roundN
#print axioms QAlgLib.CASQLSP.adiabatic_stage
#print axioms QAlgLib.CASQLSP.adiabatic_out
#print axioms QAlgLib.CASQLSP.hyp3_sched
#print axioms QAlgLib.CASQLSP.bound3_le
#print axioms QAlgLib.CASQLSP.filter_vec
#print axioms QAlgLib.CASQLSP.filter_bound
#print axioms QAlgLib.CASQLSP.gap_Htil
#print axioms QAlgLib.CASQLSP.block_Unest
#print axioms QAlgLib.CASQLSP.eval_uhC
#print axioms QAlgLib.CASQLSP.queries_uhC
#print axioms QAlgLib.CASQLSP.eval_evoC
#print axioms QAlgLib.CASQLSP.act_prepC
#print axioms QAlgLib.CASQLSP.eval_cnotPiC
#print axioms QAlgLib.CASQLSP.act_coreC
#print axioms QAlgLib.CASQLSP.queries_coreC
#print axioms QAlgLib.CASQLSP.isCondMatrix_unitary
#print axioms QAlgLib.CASQLSP.hypotheses_unitary
#print axioms QAlgLib.CASQLSP.isCondMatrix_diag
#print axioms QAlgLib.CASQLSP.diagEnc_isBlockEncoding
#print axioms QAlgLib.CASQLSP.hypotheses_diag
#print axioms QAlgLib.CASQLSP.parameters_nonempty
