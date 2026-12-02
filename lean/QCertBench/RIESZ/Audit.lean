import QCertBench.RIESZ.Sanity

/-!
# RIESZ: axioms of every result

Build with `tools/check.sh QCertBench.RIESZ.Audit`. Each line must list only `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md §2 rule 2).
-/

#print axioms QCertBench.RIESZ.statement
#print axioms QCertBench.RIESZ.rieszProjection
#print axioms QCertBench.RIESZ.circleEncircles
#print axioms QCertBench.RIESZ.bandEncircles
#print axioms QCertBench.RIESZ.offDiagonal
#print axioms QCertBench.RIESZ.rieszIntegral_eq_resolventIntegral
#print axioms QCertBench.RIESZ.rieszIntegral_eq_hermFun
#print axioms QCertBench.RIESZ.hermFun_mulVec_of_eigen
#print axioms QCertBench.RIESZ.toEuclideanCLM_hermFun_ind
#print axioms QCertBench.RIESZ.Encircles.idempotent
#print axioms QCertBench.RIESZ.Encircles.isHermitian
#print axioms QCertBench.RIESZ.Encircles.comm
#print axioms QCertBench.RIESZ.Encircles.mulVec_of_mem
#print axioms QCertBench.RIESZ.Encircles.mulVec_of_notMem
#print axioms QCertBench.RIESZ.Encircles.isUnit
#print axioms QCertBench.RIESZ.exists_resolvent_bound
#print axioms QCertBench.RIESZ.hasFDerivAt_resolventPath
#print axioms QCertBench.RIESZ.hasDerivAt_rieszIntegral
#print axioms QCertBench.RIESZ.windingNumber_circle_outside
#print axioms QCertBench.RIESZ.encircles_circle
#print axioms QCertBench.RIESZ.encircles_part
#print axioms QCertBench.RIESZ.encircles_empty
#print axioms QCertBench.RIESZ.encircles_all
#print axioms QCertBench.RIESZ.spectralSubspace_empty
#print axioms QCertBench.RIESZ.offDiagonal_hypotheses
#print axioms QCertBench.RIESZ.encircles_empty_eq_zero
#print axioms QCertBench.RIESZ.encircles_univ_eq_one
#print axioms QCertBench.RIESZ.riesz_empty_exists
#print axioms QCertBench.RIESZ.riesz_diag01
#print axioms QCertBench.RIESZ.one_sub_riesz
#print axioms QCertBench.RIESZ.offDiagonal_hasDerivAt
#print axioms QCertBench.RIESZ.offDiagonal_Icc
#print axioms QCertBench.RIESZ.offDiagonal_operators
#print axioms QCertBench.RIESZ.offDiagonal_matrices
#print axioms QCertBench.RIESZ.offDiagonal_rotating
#print axioms QCertBench.RIESZ.offDiagonal_not_trivial
