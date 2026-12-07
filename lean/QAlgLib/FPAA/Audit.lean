import QAlgLib.FPAA.Main
import QAlgLib.FPAA.Sanity

/-!
# FPAA: axiom audit

Prints the axioms the main theorem and its key lemmas depend on. Accepted code may use only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.FPAA.statement
#print axioms QAlgLib.FPAA.trace_prodBelow
#print axioms QAlgLib.FPAA.K_zero_zero
#print axioms QAlgLib.FPAA.normSq_amp_one
#print axioms QAlgLib.FPAA.eq1_proof
#print axioms QAlgLib.FPAA.programClaim_proof
#print axioms QAlgLib.FPAA.queryBound_proof
#print axioms QAlgLib.FPAA.Sanity.isOracle_bitOracle
#print axioms QAlgLib.FPAA.Sanity.L_three_explicit
