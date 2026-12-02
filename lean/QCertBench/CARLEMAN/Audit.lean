import QCertBench.CARLEMAN.Main
import QCertBench.CARLEMAN.Sanity

/-!
# CARLEMAN: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.CARLEMAN.statement
#print axioms QCertBench.CARLEMAN.lemma8
#print axioms QCertBench.CARLEMAN.lemma8_at
#print axioms QCertBench.CARLEMAN.overlap_le
#print axioms QCertBench.CARLEMAN.eqOn_solves
#print axioms QCertBench.CARLEMAN.solves_usol
#print axioms QCertBench.CARLEMAN.norm_F2r
#print axioms QCertBench.CARLEMAN.hasDerivAt_ric
#print axioms QCertBench.CARLEMAN.Sanity.eps_in_range
#print axioms QCertBench.CARLEMAN.Sanity.initial_overlap_gt
#print axioms QCertBench.CARLEMAN.Sanity.F2r_sq
