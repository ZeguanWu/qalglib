import QAlgLib.MEANSUBG.Main
import QAlgLib.MEANSUBG.Sanity

/-!
# MEANSUBG: axiom audit

The main theorem, its four parts and the key lemmas must depend only on `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md rule 2).
-/

#print axioms QAlgLib.MEANSUBG.statement
#print axioms QAlgLib.MEANSUBG.problem2
#print axioms QAlgLib.MEANSUBG.problem3
#print axioms QAlgLib.MEANSUBG.problem6
#print axioms QAlgLib.MEANSUBG.medianBoost
#print axioms QAlgLib.ADAPTIVE.Alg.probOf_repeat
#print axioms QAlgLib.ADAPTIVE.Alg.repeat_half_far_le
#print axioms QAlgLib.ADAPTIVE.Alg.repeat_le_of_bad
#print axioms QAlgLib.MEANSUBG.stage_bad_le
#print axioms QAlgLib.MEANSUBG.search_fail
#print axioms QAlgLib.MEANSUBG.search_cost
#print axioms QAlgLib.MEANSUBG.outcomeProb_draw
#print axioms QAlgLib.MEANSUBG.good_draw_le
#print axioms QAlgLib.MEANSUBG.Sanity.variance_two_point
#print axioms QAlgLib.MEANSUBG.Sanity.problem2_hyp_far
#print axioms QAlgLib.MEANSUBG.Sanity.problem6_hyp
