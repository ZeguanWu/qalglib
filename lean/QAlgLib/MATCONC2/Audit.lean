import QAlgLib.MATCONC2.MainB2
import QAlgLib.MATCONC2.PartB1
import QAlgLib.MATCONC2.Sanity

/-!
# MATCONC2: axiom audit

Prints the axioms of the main theorem `statementB2` and its three parts, of the form of matrix Bernstein
with an upper bound on the variance (`matrixBernstein_of_le`), of Fact 2 (`rademacherSeries`), of the
route (Tropp's Theorem 1.6 for summands bounded everywhere and its steps: Lemma 6.7, Corollary 3.3,
Lemma 3.4, Corollary 3.7, the dilation, the choice of `θ`; the binomial moment generating function), and
of the checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2). No theorem of this item takes a flagged result (`items/FLAGGED_RESULTS.md`) as a
hypothesis.
-/

#print axioms QAlgLib.MATCONC2.statementB2
#print axioms QAlgLib.MATCONC2.matrixBernstein
#print axioms QAlgLib.MATCONC2.matrixBernsteinTail
#print axioms QAlgLib.MATCONC2.binomialChernoff
#print axioms QAlgLib.MATCONC2.matrixBernstein_of_le
#print axioms QAlgLib.MATCONC2.rademacherSeries
#print axioms QAlgLib.MATCONC2.prob_lt_norm_le_of_family
#print axioms QAlgLib.MATCONC2.prob_lt_norm_le
#print axioms QAlgLib.MATCONC2.prob_lt_norm_le_exp
#print axioms QAlgLib.MATCONC2.integral_trExp_sum_le_exp
#print axioms QAlgLib.MATCONC2.integral_trExp_sum_le
#print axioms QAlgLib.MATCONC2.integral_trExp_le
#print axioms QAlgLib.MATCONC2.log_integral_exp_le
#print axioms QAlgLib.MATCONC2.integral_exp_le
#print axioms QAlgLib.MATCONC2.norm_dil_le
#print axioms QAlgLib.MATCONC2.bennett_exponent_le
#print axioms QAlgLib.MATCONC2.le_bennettH
#print axioms QAlgLib.MATCONC2.exp_le_quad
#print axioms QAlgLib.MATCONC2.integral_exp_binomial
#print axioms QAlgLib.MATCONC2.isBernsteinFamily_coins
#print axioms QAlgLib.MATCONC2.matVar_coins
#print axioms QAlgLib.MATCONC2.hyps_chernoff
#print axioms QAlgLib.MATCONC2.not_bernsteinTail_of_neg
#print axioms QAlgLib.MATCONC2.hyps_hansonWright
#print axioms QAlgLib.MATCONC2.frobSq_eq_trace
#print axioms QAlgLib.MATCONC2.frobSq_one
#print axioms QAlgLib.MATCONC2.hyps_decoupling
