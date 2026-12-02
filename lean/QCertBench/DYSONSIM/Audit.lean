import QCertBench.DYSONSIM.Main
import QCertBench.DYSONSIM.Sanity

/-!
# DYSONSIM: axiom audit

Prints the axioms of the main theorem and of the results it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.DYSONSIM.statement
#print axioms QCertBench.DYSONSIM.theorem3
#print axioms QCertBench.DYSONSIM.theorem3_of_lemma5
#print axioms QCertBench.DYSONSIM.oracleForm
#print axioms QCertBench.DYSONSIM.queryBound
#print axioms QCertBench.DYSONSIM.qubitBound
#print axioms QCertBench.DYSONSIM.inner_run
#print axioms QCertBench.DYSONSIM.inner_tds
#print axioms QCertBench.DYSONSIM.block_ltOp
#print axioms QCertBench.DYSONSIM.inner_Yseq
#print axioms QCertBench.DYSONSIM.realizable_perm
#print axioms QCertBench.DYSONSIM.realizable_diag
#print axioms QCertBench.DYSONSIM.exists_prep
#print axioms QCertBench.DYSONSIM.Sanity.hypotheses_hold
#print axioms QCertBench.DYSONSIM.Sanity.at_time_zero
#print axioms QCertBench.DYSONSIM.Sanity.not_without_hermitian
