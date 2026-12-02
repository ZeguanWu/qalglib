import QCertBench.MATPOWER.Main
import QCertBench.MATPOWER.Sanity

/-!
# MATPOWER: axiom audit

Prints the axioms of the main theorem, of its parts and steps, and of the checks in `Sanity.lean`. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.MATPOWER.statement
#print axioms QCertBench.MATPOWER.lemma50
#print axioms QCertBench.MATPOWER.theorem7
#print axioms QCertBench.MATPOWER.lemma52
#print axioms QCertBench.MATPOWER.corollary54_of
#print axioms QCertBench.MATPOWER.corollary55_of
#print axioms QCertBench.MATPOWER.lemma9_of
#print axioms QCertBench.MATPOWER.lemma10_of
#print axioms QCertBench.MATPOWER.statement_of_thm53
#print axioms QCertBench.MATPOWER.thm53_of_smoothham
#print axioms QCertBench.MATPOWER.hermAlg_enc
#print axioms QCertBench.MATPOWER.norm_sub_one_le
#print axioms QCertBench.MATPOWER.sum_abs_binom_le_two
#print axioms QCertBench.MATPOWER.hasSum_abs_binom_neg
#print axioms QCertBench.MATPOWER.sandwiched_one
#print axioms QCertBench.MATPOWER.hyps_hold
#print axioms QCertBench.MATPOWER.eval_call
#print axioms QCertBench.MATPOWER.uses_call
#print axioms QCertBench.MATPOWER.signedVal_zero
#print axioms QCertBench.MATPOWER.signedVal_one
#print axioms QCertBench.MATPOWER.ctrlSim_zero
