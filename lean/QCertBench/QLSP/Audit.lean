import QCertBench.QLSP.Main
import QCertBench.QLSP.Sanity

/-!
# QLSP: axiom audit

Prints the axioms of the main theorem, of its five parts, and of the checks in `Sanity.lean`. Each
must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.QLSP.statement
#print axioms QCertBench.QLSP.invertible
#print axioms QCertBench.QLSP.targetUnit
#print axioms QCertBench.QLSP.targetsAgree
#print axioms QCertBench.QLSP.conditionNorm
#print axioms QCertBench.QLSP.errorConvention
#print axioms QCertBench.QLSP.isQLSPMatrix_scalar
#print axioms QCertBench.QLSP.isQLSPMatrix_one
#print axioms QCertBench.QLSP.isQLSPMatrix_inv
#print axioms QCertBench.QLSP.isQLSPMatrix_neg_one
#print axioms QCertBench.QLSP.exists_isStatePrep
#print axioms QCertBench.QLSP.hypotheses_hold
#print axioms QCertBench.QLSP.solves_selfProgram
#print axioms QCertBench.QLSP.gateCost_selfProgram
#print axioms QCertBench.QLSP.queries_selfProgram
#print axioms QCertBench.QLSP.not_isApproxOutput_of_orthogonal
#print axioms QCertBench.QLSP.isApproxSolPhase_of_isApproxSol
#print axioms QCertBench.QLSP.isApproxOutput_tensor
#print axioms QCertBench.QLSP.isApproxOutput_zero_iff
#print axioms QCertBench.QLSP.isStatePrep_smul
