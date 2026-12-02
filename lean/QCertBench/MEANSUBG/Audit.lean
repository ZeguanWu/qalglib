import QCertBench.MEANSUBG.Main
import QCertBench.MEANSUBG.Sanity

/-!
# MEANSUBG: axiom audit

The main theorem, its four parts and the key lemmas must depend only on `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md rule 2).
-/

#print axioms QCertBench.MEANSUBG.statement
#print axioms QCertBench.MEANSUBG.problem2
#print axioms QCertBench.MEANSUBG.problem3
#print axioms QCertBench.MEANSUBG.problem6
#print axioms QCertBench.MEANSUBG.medianBoost
#print axioms QCertBench.ADAPTIVE.Alg.probOf_repeat
#print axioms QCertBench.ADAPTIVE.Alg.repeat_half_far_le
#print axioms QCertBench.ADAPTIVE.Alg.repeat_le_of_bad
#print axioms QCertBench.MEANSUBG.stage_bad_le
#print axioms QCertBench.MEANSUBG.search_fail
#print axioms QCertBench.MEANSUBG.search_cost
#print axioms QCertBench.MEANSUBG.outcomeProb_draw
#print axioms QCertBench.MEANSUBG.good_draw_le
#print axioms QCertBench.MEANSUBG.Sanity.variance_two_point
#print axioms QCertBench.MEANSUBG.Sanity.problem2_hyp_far
#print axioms QCertBench.MEANSUBG.Sanity.problem6_hyp
