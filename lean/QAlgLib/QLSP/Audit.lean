import QAlgLib.QLSP.Main
import QAlgLib.QLSP.Sanity

/-!
# QLSP: axiom audit

Prints the axioms of the main theorem, of its five parts, and of the checks in `Sanity.lean`. Each
must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.QLSP.statement
#print axioms QAlgLib.QLSP.invertible
#print axioms QAlgLib.QLSP.targetUnit
#print axioms QAlgLib.QLSP.targetsAgree
#print axioms QAlgLib.QLSP.conditionNorm
#print axioms QAlgLib.QLSP.errorConvention
#print axioms QAlgLib.QLSP.isQLSPMatrix_scalar
#print axioms QAlgLib.QLSP.isQLSPMatrix_one
#print axioms QAlgLib.QLSP.isQLSPMatrix_inv
#print axioms QAlgLib.QLSP.isQLSPMatrix_neg_one
#print axioms QAlgLib.QLSP.exists_isStatePrep
#print axioms QAlgLib.QLSP.hypotheses_hold
#print axioms QAlgLib.QLSP.solves_selfProgram
#print axioms QAlgLib.QLSP.gateCost_selfProgram
#print axioms QAlgLib.QLSP.queries_selfProgram
#print axioms QAlgLib.QLSP.not_isApproxOutput_of_orthogonal
#print axioms QAlgLib.QLSP.isApproxSolPhase_of_isApproxSol
#print axioms QAlgLib.QLSP.isApproxOutput_tensor
#print axioms QAlgLib.QLSP.isApproxOutput_zero_iff
#print axioms QAlgLib.QLSP.isStatePrep_smul
