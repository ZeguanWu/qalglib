import QAlgLib.CARLEMAN.Main
import QAlgLib.CARLEMAN.Sanity

/-!
# CARLEMAN: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.CARLEMAN.statement
#print axioms QAlgLib.CARLEMAN.lemma8
#print axioms QAlgLib.CARLEMAN.lemma8_at
#print axioms QAlgLib.CARLEMAN.overlap_le
#print axioms QAlgLib.CARLEMAN.eqOn_solves
#print axioms QAlgLib.CARLEMAN.solves_usol
#print axioms QAlgLib.CARLEMAN.norm_F2r
#print axioms QAlgLib.CARLEMAN.hasDerivAt_ric
#print axioms QAlgLib.CARLEMAN.Sanity.eps_in_range
#print axioms QAlgLib.CARLEMAN.Sanity.initial_overlap_gt
#print axioms QAlgLib.CARLEMAN.Sanity.F2r_sq
