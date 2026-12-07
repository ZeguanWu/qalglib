import QAlgLib.AGGWTOMO.Main
import QAlgLib.AGGWTOMO.Sanity

/-!
# AGGWTOMO: axiom audit

Prints the axioms of the main theorem, of each claim, and of the checks in `Sanity.lean`. Each must
list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.AGGWTOMO.statement
#print axioms QAlgLib.AGGWTOMO.lemma6
#print axioms QAlgLib.AGGWTOMO.lemma3
#print axioms QAlgLib.AGGWTOMO.phaseRemark
#print axioms QAlgLib.AGGWTOMO.lemma5
#print axioms QAlgLib.AGGWTOMO.footnote3
#print axioms QAlgLib.AGGWTOMO.cor9GradBound
#print axioms QAlgLib.AGGWTOMO.cor9Closeness
#print axioms QAlgLib.AGGWTOMO.corollary9
#print axioms QAlgLib.AGGWTOMO.proposition22
#print axioms QAlgLib.AGGWTOMO.theorem23
#print axioms QAlgLib.AGGWTOMO.one_hyps
#print axioms QAlgLib.AGGWTOMO.d_one
#print axioms QAlgLib.AGGWTOMO.basis_hyps
#print axioms QAlgLib.AGGWTOMO.trivial_eps
#print axioms QAlgLib.AGGWTOMO.zero_estimate_fails
#print axioms QAlgLib.AGGWTOMO.cor9_hyps
#print axioms QAlgLib.AGGWTOMO.cor9_event_nonempty
#print axioms QAlgLib.AGGWTOMO.lemma3_same_prep
#print axioms QAlgLib.AGGWTOMO.ranges
