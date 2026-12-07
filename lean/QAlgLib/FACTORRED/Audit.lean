import QAlgLib.FACTORRED.Main
import QAlgLib.FACTORRED.Sanity

/-!
# FACTORRED: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.FACTORRED.statement
#print axioms QAlgLib.FACTORRED.sqrtFactor
#print axioms QAlgLib.FACTORRED.orderFactor
#print axioms QAlgLib.FACTORRED.halfOrder
#print axioms QAlgLib.FACTORRED.failImp
#print axioms QAlgLib.FACTORRED.goodProb
#print axioms QAlgLib.FACTORRED.algorithm
#print axioms QAlgLib.FACTORRED.nontrivialFactor_gcd_sub
#print axioms QAlgLib.FACTORRED.card_units_filter
#print axioms QAlgLib.FACTORRED.half_cyclic
#print axioms QAlgLib.FACTORRED.half_cyclic_v2
#print axioms QAlgLib.FACTORRED.v2_localOrd
#print axioms QAlgLib.FACTORRED.card_agree_le
#print axioms QAlgLib.FACTORRED.card_bad_le
#print axioms QAlgLib.FACTORRED.reduce_correct
#print axioms QAlgLib.FACTORRED.successFrac_ge
#print axioms QAlgLib.FACTORRED.Sanity.nc_bound_false
#print axioms QAlgLib.FACTORRED.Sanity.shor_bound_tight_21
#print axioms QAlgLib.FACTORRED.Sanity.ninetyone
#print axioms QAlgLib.FACTORRED.Sanity.reduce_21_2
