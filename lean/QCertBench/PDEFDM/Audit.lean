import QCertBench.PDEFDM.Main
import QCertBench.PDEFDM.Sanity

/-!
# PDEFDM: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.PDEFDM.statement
#print axioms QCertBench.PDEFDM.eq38
#print axioms QCertBench.PDEFDM.eq323
#print axioms QCertBench.PDEFDM.normBound
#print axioms QCertBench.PDEFDM.zeroRowSums
#print axioms QCertBench.PDEFDM.eigenpairs
#print axioms QCertBench.PDEFDM.lambda1
#print axioms QCertBench.PDEFDM.kronNorm
#print axioms QCertBench.PDEFDM.kronEigen
#print axioms QCertBench.PDEFDM.lap_singular
#print axioms QCertBench.PDEFDM.abs_cos_sub_le
#print axioms QCertBench.PDEFDM.norm_lapTerm_le
#print axioms QCertBench.PDEFDM.Sanity.coeff_k1
#print axioms QCertBench.PDEFDM.Sanity.coeff_k2
#print axioms QCertBench.PDEFDM.Sanity.kcond_exists
