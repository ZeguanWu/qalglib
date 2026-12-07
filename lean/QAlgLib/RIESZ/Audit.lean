import QAlgLib.RIESZ.Sanity

/-!
# RIESZ: axioms of every result

Build with `tools/check.sh QAlgLib.RIESZ.Audit`. Each line must list only `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md §2 rule 2).
-/

#print axioms QAlgLib.RIESZ.statement
#print axioms QAlgLib.RIESZ.rieszProjection
#print axioms QAlgLib.RIESZ.circleEncircles
#print axioms QAlgLib.RIESZ.bandEncircles
#print axioms QAlgLib.RIESZ.offDiagonal
#print axioms QAlgLib.RIESZ.rieszIntegral_eq_resolventIntegral
#print axioms QAlgLib.RIESZ.rieszIntegral_eq_hermFun
#print axioms QAlgLib.RIESZ.hermFun_mulVec_of_eigen
#print axioms QAlgLib.RIESZ.toEuclideanCLM_hermFun_ind
#print axioms QAlgLib.RIESZ.Encircles.idempotent
#print axioms QAlgLib.RIESZ.Encircles.isHermitian
#print axioms QAlgLib.RIESZ.Encircles.comm
#print axioms QAlgLib.RIESZ.Encircles.mulVec_of_mem
#print axioms QAlgLib.RIESZ.Encircles.mulVec_of_notMem
#print axioms QAlgLib.RIESZ.Encircles.isUnit
#print axioms QAlgLib.RIESZ.exists_resolvent_bound
#print axioms QAlgLib.RIESZ.hasFDerivAt_resolventPath
#print axioms QAlgLib.RIESZ.hasDerivAt_rieszIntegral
#print axioms QAlgLib.RIESZ.windingNumber_circle_outside
#print axioms QAlgLib.RIESZ.encircles_circle
#print axioms QAlgLib.RIESZ.encircles_part
#print axioms QAlgLib.RIESZ.encircles_empty
#print axioms QAlgLib.RIESZ.encircles_all
#print axioms QAlgLib.RIESZ.spectralSubspace_empty
#print axioms QAlgLib.RIESZ.offDiagonal_hypotheses
#print axioms QAlgLib.RIESZ.encircles_empty_eq_zero
#print axioms QAlgLib.RIESZ.encircles_univ_eq_one
#print axioms QAlgLib.RIESZ.riesz_empty_exists
#print axioms QAlgLib.RIESZ.riesz_diag01
#print axioms QAlgLib.RIESZ.one_sub_riesz
#print axioms QAlgLib.RIESZ.offDiagonal_hasDerivAt
#print axioms QAlgLib.RIESZ.offDiagonal_Icc
#print axioms QAlgLib.RIESZ.offDiagonal_operators
#print axioms QAlgLib.RIESZ.offDiagonal_matrices
#print axioms QAlgLib.RIESZ.offDiagonal_rotating
#print axioms QAlgLib.RIESZ.offDiagonal_not_trivial
