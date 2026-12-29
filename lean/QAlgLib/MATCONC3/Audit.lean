import QAlgLib.MATCONC3.Main

/-!
# MATCONC3: axiom audit

Prints the axioms of the main theorems `hansonWright` (Fact 1), `decoupling` (Fact 3) and
`statementB1` (Facts 1–3), and of the main steps of their routes. Each must list only `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2). No theorem of this item takes a flagged
result (`items/FLAGGED_RESULTS.md`) as a hypothesis.
-/

#print axioms QAlgLib.MATCONC3.statementB1
#print axioms QAlgLib.MATCONC3.hansonWright
#print axioms QAlgLib.MATCONC3.decoupling
#print axioms QAlgLib.MATCONC3.prob_tail_le
#print axioms QAlgLib.MATCONC3.sum_exp_chaos_le
#print axioms QAlgLib.MATCONC3.sum_exp_dchaos_le
#print axioms QAlgLib.MATCONC3.sum_exp_signs_le
#print axioms QAlgLib.MATCONC3.integral_exp_sum_gauss
#print axioms QAlgLib.MATCONC3.integral_exp_quad_le
#print axioms QAlgLib.MATCONC3.bonami
#print axioms QAlgLib.MATCONC3.card_le_card_nonneg
#print axioms QAlgLib.MATCONC3.card_le_card_swap
#print axioms QAlgLib.MATCONC3.measurePreserving_swapAt
#print axioms QAlgLib.MATCONC3.prob_ssum_le
#print axioms QAlgLib.MATCONC3.prob_le_three
#print axioms QAlgLib.MATCONC3.decouple_core
