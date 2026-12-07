import QAlgLib.BBHTAVG.Main
import QAlgLib.BBHTAVG.Sanity

/-!
# BBHTAVG: axiom audit

Prints the axioms the main theorem depends on, then those of the lemmas later items use and of the
sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.BBHTAVG.statement

#print axioms QAlgLib.BBHTAVG.lemma1_proof
#print axioms QAlgLib.BBHTAVG.lemma1Special_proof
#print axioms QAlgLib.BBHTAVG.sum_cos_mul_sin
#print axioms QAlgLib.BBHTAVG.average_proof
#print axioms QAlgLib.BBHTAVG.lemma2_proof
#print axioms QAlgLib.BBHTAVG.solutionProb_iterate

#print axioms QAlgLib.BBHTAVG.hyps_hold
#print axioms QAlgLib.BBHTAVG.sin_two_mul_ne_zero_iff
#print axioms QAlgLib.BBHTAVG.lemma1_needs_hyp
#print axioms QAlgLib.BBHTAVG.closedForm_needs_hyp
#print axioms QAlgLib.BBHTAVG.bound_needs_pos
#print axioms QAlgLib.BBHTAVG.initialState_eq_psi
#print axioms QAlgLib.BBHTAVG.recurrence
#print axioms QAlgLib.BBHTAVG.average_weight
#print axioms QAlgLib.BBHTAVG.closedForm_one
#print axioms QAlgLib.BBHTAVG.printed_bound_false
#print axioms QAlgLib.BBHTAVG.eq9_false_at_one
