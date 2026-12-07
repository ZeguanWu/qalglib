import QAlgLib.DYSONSIM.Main
import QAlgLib.DYSONSIM.Sanity

/-!
# DYSONSIM: axiom audit

Prints the axioms of the main theorem and of the results it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.DYSONSIM.statement
#print axioms QAlgLib.DYSONSIM.theorem3
#print axioms QAlgLib.DYSONSIM.theorem3_of_lemma5
#print axioms QAlgLib.DYSONSIM.oracleForm
#print axioms QAlgLib.DYSONSIM.queryBound
#print axioms QAlgLib.DYSONSIM.qubitBound
#print axioms QAlgLib.DYSONSIM.inner_run
#print axioms QAlgLib.DYSONSIM.inner_tds
#print axioms QAlgLib.DYSONSIM.block_ltOp
#print axioms QAlgLib.DYSONSIM.inner_Yseq
#print axioms QAlgLib.DYSONSIM.realizable_perm
#print axioms QAlgLib.DYSONSIM.realizable_diag
#print axioms QAlgLib.DYSONSIM.exists_prep
#print axioms QAlgLib.DYSONSIM.Sanity.hypotheses_hold
#print axioms QAlgLib.DYSONSIM.Sanity.at_time_zero
#print axioms QAlgLib.DYSONSIM.Sanity.not_without_hermitian
