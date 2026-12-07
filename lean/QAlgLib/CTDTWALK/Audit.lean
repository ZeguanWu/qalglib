import QAlgLib.CTDTWALK.Main
import QAlgLib.CTDTWALK.Sanity

/-!
# CTDTWALK: axiom audit

Prints the axioms of the main theorem `statement`, of its seven parts, of the key lemmas and of the
sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.CTDTWALK.statement

#print axioms QAlgLib.CTDTWALK.construction
#print axioms QAlgLib.CTDTWALK.theorem1
#print axioms QAlgLib.CTDTWALK.theorem2
#print axioms QAlgLib.CTDTWALK.lazyWalk
#print axioms QAlgLib.CTDTWALK.eq26
#print axioms QAlgLib.CTDTWALK.printedEq8
#print axioms QAlgLib.CTDTWALK.printedEq17

#print axioms QAlgLib.CTDTWALK.theorem1_abstract
#print axioms QAlgLib.CTDTWALK.walkSim_eq
#print axioms QAlgLib.CTDTWALK.abs_arcsin_sub_le
#print axioms QAlgLib.CTDTWALK.sim_bound
#print axioms QAlgLib.CTDTWALK.theorem2_abstract
#print axioms QAlgLib.CTDTWALK.isoT_isometry
#print axioms QAlgLib.CTDTWALK.isoT_swap
#print axioms QAlgLib.CTDTWALK.norm_le_absMat

#print axioms QAlgLib.CTDTWALK.edge_hyps
#print axioms QAlgLib.CTDTWALK.ex_hyps
#print axioms QAlgLib.CTDTWALK.one_isInput
