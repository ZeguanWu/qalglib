import QCertBench.FACTORRED.Main
import QCertBench.FACTORRED.Sanity

/-!
# FACTORRED: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.FACTORRED.statement
#print axioms QCertBench.FACTORRED.sqrtFactor
#print axioms QCertBench.FACTORRED.orderFactor
#print axioms QCertBench.FACTORRED.halfOrder
#print axioms QCertBench.FACTORRED.failImp
#print axioms QCertBench.FACTORRED.goodProb
#print axioms QCertBench.FACTORRED.algorithm
#print axioms QCertBench.FACTORRED.nontrivialFactor_gcd_sub
#print axioms QCertBench.FACTORRED.card_units_filter
#print axioms QCertBench.FACTORRED.half_cyclic
#print axioms QCertBench.FACTORRED.half_cyclic_v2
#print axioms QCertBench.FACTORRED.v2_localOrd
#print axioms QCertBench.FACTORRED.card_agree_le
#print axioms QCertBench.FACTORRED.card_bad_le
#print axioms QCertBench.FACTORRED.reduce_correct
#print axioms QCertBench.FACTORRED.successFrac_ge
#print axioms QCertBench.FACTORRED.Sanity.nc_bound_false
#print axioms QCertBench.FACTORRED.Sanity.shor_bound_tight_21
#print axioms QCertBench.FACTORRED.Sanity.ninetyone
#print axioms QCertBench.FACTORRED.Sanity.reduce_21_2
