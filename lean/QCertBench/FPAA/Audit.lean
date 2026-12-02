import QCertBench.FPAA.Main
import QCertBench.FPAA.Sanity

/-!
# FPAA: axiom audit

Prints the axioms the main theorem and its key lemmas depend on. Accepted code may use only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.FPAA.statement
#print axioms QCertBench.FPAA.trace_prodBelow
#print axioms QCertBench.FPAA.K_zero_zero
#print axioms QCertBench.FPAA.normSq_amp_one
#print axioms QCertBench.FPAA.eq1_proof
#print axioms QCertBench.FPAA.programClaim_proof
#print axioms QCertBench.FPAA.queryBound_proof
#print axioms QCertBench.FPAA.Sanity.isOracle_bitOracle
#print axioms QCertBench.FPAA.Sanity.L_three_explicit
