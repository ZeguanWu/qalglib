import QAlgLib.PDEFDM.Main
import QAlgLib.PDEFDM.Sanity

/-!
# PDEFDM: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.PDEFDM.statement
#print axioms QAlgLib.PDEFDM.eq38
#print axioms QAlgLib.PDEFDM.eq323
#print axioms QAlgLib.PDEFDM.normBound
#print axioms QAlgLib.PDEFDM.zeroRowSums
#print axioms QAlgLib.PDEFDM.eigenpairs
#print axioms QAlgLib.PDEFDM.lambda1
#print axioms QAlgLib.PDEFDM.kronNorm
#print axioms QAlgLib.PDEFDM.kronEigen
#print axioms QAlgLib.PDEFDM.lap_singular
#print axioms QAlgLib.PDEFDM.abs_cos_sub_le
#print axioms QAlgLib.PDEFDM.norm_lapTerm_le
#print axioms QAlgLib.PDEFDM.Sanity.coeff_k1
#print axioms QAlgLib.PDEFDM.Sanity.coeff_k2
#print axioms QAlgLib.PDEFDM.Sanity.kcond_exists
