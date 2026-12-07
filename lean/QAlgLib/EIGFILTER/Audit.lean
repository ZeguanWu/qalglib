import QAlgLib.EIGFILTER.Main
import QAlgLib.EIGFILTER.Sanity

/-!
# EIGFILTER: axiom audit

Each main result must depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.EIGFILTER.statement
#print axioms QAlgLib.EIGFILTER.shape
#print axioms QAlgLib.EIGFILTER.lemma2i
#print axioms QAlgLib.EIGFILTER.lemma2ii
#print axioms QAlgLib.EIGFILTER.lemma2iii
#print axioms QAlgLib.EIGFILTER.lemma12
#print axioms QAlgLib.EIGFILTER.lemma13
#print axioms QAlgLib.EIGFILTER.filterBound
#print axioms QAlgLib.EIGFILTER.theorem3
#print axioms QAlgLib.EIGFILTER.block_filterCirc
#print axioms QAlgLib.EIGFILTER.queries_filterCirc
#print axioms QAlgLib.EIGFILTER.size_filterCirc
#print axioms QAlgLib.EIGFILTER.encV_isBlockEncoding
#print axioms QAlgLib.EIGFILTER.eval_subst
#print axioms QAlgLib.EIGFILTER.Sanity.Rpoly_one_eval
#print axioms QAlgLib.EIGFILTER.Sanity.theorem3_hyps
#print axioms QAlgLib.EIGFILTER.Sanity.theorem3_target_nontrivial
