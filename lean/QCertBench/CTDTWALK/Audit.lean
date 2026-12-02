import QCertBench.CTDTWALK.Main
import QCertBench.CTDTWALK.Sanity

/-!
# CTDTWALK: axiom audit

Prints the axioms of the main theorem `statement`, of its seven parts, of the key lemmas and of the
sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.CTDTWALK.statement

#print axioms QCertBench.CTDTWALK.construction
#print axioms QCertBench.CTDTWALK.theorem1
#print axioms QCertBench.CTDTWALK.theorem2
#print axioms QCertBench.CTDTWALK.lazyWalk
#print axioms QCertBench.CTDTWALK.eq26
#print axioms QCertBench.CTDTWALK.printedEq8
#print axioms QCertBench.CTDTWALK.printedEq17

#print axioms QCertBench.CTDTWALK.theorem1_abstract
#print axioms QCertBench.CTDTWALK.walkSim_eq
#print axioms QCertBench.CTDTWALK.abs_arcsin_sub_le
#print axioms QCertBench.CTDTWALK.sim_bound
#print axioms QCertBench.CTDTWALK.theorem2_abstract
#print axioms QCertBench.CTDTWALK.isoT_isometry
#print axioms QCertBench.CTDTWALK.isoT_swap
#print axioms QCertBench.CTDTWALK.norm_le_absMat

#print axioms QCertBench.CTDTWALK.edge_hyps
#print axioms QCertBench.CTDTWALK.ex_hyps
#print axioms QCertBench.CTDTWALK.one_isInput
