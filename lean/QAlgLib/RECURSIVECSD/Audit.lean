import QAlgLib.RECURSIVECSD.Main
import QAlgLib.RECURSIVECSD.Sanity2

/-!
# RECURSIVECSD: axiom audit

Prints the axioms of the main theorems `statement2` and `statement` and their parts, of the route lemmas (the recursion
`recursive`, one step `csd_step`, the regrouping `oprod_regroup`, the conversions
`isMCSingle_of_supp` and `isMCLast_of_supp`, the extra lemma `tpos_mul_two_pow`), and of the checks
in `Sanity.lean` and `Sanity2.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md,
hard rule 2).
-/

#print axioms QAlgLib.RECURSIVECSD.statement2
#print axioms QAlgLib.RECURSIVECSD.groupingAll
#print axioms QAlgLib.RECURSIVECSD.supp_of_isMCSingle
#print axioms QAlgLib.RECURSIVECSD.statement
#print axioms QAlgLib.RECURSIVECSD.tposRange
#print axioms QAlgLib.RECURSIVECSD.prop34
#print axioms QAlgLib.RECURSIVECSD.tposBlocks
#print axioms QAlgLib.RECURSIVECSD.tanTheorem35
#print axioms QAlgLib.RECURSIVECSD.grouping
#print axioms QAlgLib.RECURSIVECSD.converse
#print axioms QAlgLib.RECURSIVECSD.recursive
#print axioms QAlgLib.RECURSIVECSD.csd_step
#print axioms QAlgLib.RECURSIVECSD.oprod_regroup
#print axioms QAlgLib.RECURSIVECSD.isMCSingle_of_supp
#print axioms QAlgLib.RECURSIVECSD.isMCLast_of_supp
#print axioms QAlgLib.RECURSIVECSD.tpos_mul_two_pow
#print axioms QAlgLib.RECURSIVECSD.hyps_theorem35
#print axioms QAlgLib.RECURSIVECSD.hyps_grouping
#print axioms QAlgLib.RECURSIVECSD.hyps_converse
#print axioms QAlgLib.RECURSIVECSD.ucOp_apply
#print axioms QAlgLib.RECURSIVECSD.mcOne_last
#print axioms QAlgLib.RECURSIVECSD.tpos_three
#print axioms QAlgLib.RECURSIVECSD.tpos_four_fourteen
#print axioms QAlgLib.RECURSIVECSD.tpos_five_thirty
#print axioms QAlgLib.RECURSIVECSD.isMCSingle_one
#print axioms QAlgLib.RECURSIVECSD.not_isMCSingle_xx
#print axioms QAlgLib.RECURSIVECSD.mcOne_eq_sum_embed
#print axioms QAlgLib.RECURSIVECSD.tpos_five_one
#print axioms QAlgLib.RECURSIVECSD.hyps_groupingAll
#print axioms QAlgLib.RECURSIVECSD.not_isMCLast_xx
