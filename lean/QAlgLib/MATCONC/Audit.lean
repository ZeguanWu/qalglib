import QAlgLib.MATCONC.Main
import QAlgLib.MATCONC.Sanity

/-!
# MATCONC: axiom audit

Prints the axioms of the main theorem and its two parts, of the form of part (a) with an upper bound on
the variance parameter (`prob_norm_ge_le`), of the route (Ruskai's integral and joint convexity, Klein's
inequality, Lieb's theorem in both forms, Tropp's Lemma 3.4 for signs), and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2). No theorem of this item takes a flagged result (`items/FLAGGED_RESULTS.md`) as a hypothesis.
-/

#print axioms QAlgLib.MATCONC.statement
#print axioms QAlgLib.MATCONC.lemmaII4
#print axioms QAlgLib.MATCONC.rademacherHoeffding
#print axioms QAlgLib.MATCONC.prob_norm_ge_le
#print axioms QAlgLib.MATCONC.neg_log_eq
#print axioms QAlgLib.MATCONC.relEnt_nonneg
#print axioms QAlgLib.MATCONC.relEnt_eq_integral
#print axioms QAlgLib.MATCONC.relEnt_jointly_convex
#print axioms QAlgLib.MATCONC.lieb_exp
#print axioms QAlgLib.MATCONC.lieb
#print axioms QAlgLib.MATCONC.sum_trExp_le
#print axioms QAlgLib.MATCONC.sum_trExp_series_le
#print axioms QAlgLib.MATCONC.isRademacherFamily_coins
#print axioms QAlgLib.MATCONC.hyps_lemmaII4
#print axioms QAlgLib.MATCONC.hyps_hoeffding
#print axioms QAlgLib.MATCONC.varianceParam_one_one
#print axioms QAlgLib.MATCONC.hoeffding_rhs
#print axioms QAlgLib.MATCONC.not_bound_of_isEmpty
