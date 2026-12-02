import QCertBench.BBHTAVG.Main
import QCertBench.BBHTAVG.Sanity

/-!
# BBHTAVG: axiom audit

Prints the axioms the main theorem depends on, then those of the lemmas later items use and of the
sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.BBHTAVG.statement

#print axioms QCertBench.BBHTAVG.lemma1_proof
#print axioms QCertBench.BBHTAVG.lemma1Special_proof
#print axioms QCertBench.BBHTAVG.sum_cos_mul_sin
#print axioms QCertBench.BBHTAVG.average_proof
#print axioms QCertBench.BBHTAVG.lemma2_proof
#print axioms QCertBench.BBHTAVG.solutionProb_iterate

#print axioms QCertBench.BBHTAVG.hyps_hold
#print axioms QCertBench.BBHTAVG.sin_two_mul_ne_zero_iff
#print axioms QCertBench.BBHTAVG.lemma1_needs_hyp
#print axioms QCertBench.BBHTAVG.closedForm_needs_hyp
#print axioms QCertBench.BBHTAVG.bound_needs_pos
#print axioms QCertBench.BBHTAVG.initialState_eq_psi
#print axioms QCertBench.BBHTAVG.recurrence
#print axioms QCertBench.BBHTAVG.average_weight
#print axioms QCertBench.BBHTAVG.closedForm_one
#print axioms QCertBench.BBHTAVG.printed_bound_false
#print axioms QCertBench.BBHTAVG.eq9_false_at_one
