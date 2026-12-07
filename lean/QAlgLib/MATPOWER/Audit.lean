import QAlgLib.MATPOWER.Main
import QAlgLib.MATPOWER.Sanity

/-!
# MATPOWER: axiom audit

Prints the axioms of the main theorem, of its parts and steps, and of the checks in `Sanity.lean`. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.MATPOWER.statement
#print axioms QAlgLib.MATPOWER.lemma50
#print axioms QAlgLib.MATPOWER.theorem7
#print axioms QAlgLib.MATPOWER.lemma52
#print axioms QAlgLib.MATPOWER.corollary54_of
#print axioms QAlgLib.MATPOWER.corollary55_of
#print axioms QAlgLib.MATPOWER.lemma9_of
#print axioms QAlgLib.MATPOWER.lemma10_of
#print axioms QAlgLib.MATPOWER.statement_of_thm53
#print axioms QAlgLib.MATPOWER.thm53_of_smoothham
#print axioms QAlgLib.MATPOWER.hermAlg_enc
#print axioms QAlgLib.MATPOWER.norm_sub_one_le
#print axioms QAlgLib.MATPOWER.sum_abs_binom_le_two
#print axioms QAlgLib.MATPOWER.hasSum_abs_binom_neg
#print axioms QAlgLib.MATPOWER.sandwiched_one
#print axioms QAlgLib.MATPOWER.hyps_hold
#print axioms QAlgLib.MATPOWER.eval_call
#print axioms QAlgLib.MATPOWER.uses_call
#print axioms QAlgLib.MATPOWER.signedVal_zero
#print axioms QAlgLib.MATPOWER.signedVal_one
#print axioms QAlgLib.MATPOWER.ctrlSim_zero
