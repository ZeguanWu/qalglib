import QAlgLib.OAA2D.Main
import QAlgLib.OAA2D.Sanity

/-!
# OAA2D: axiom audit

Prints the axioms the main theorem depends on, then those of the lemmas later items use and of the
sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.OAA2D.statement

#print axioms QAlgLib.OAA2D.subspaceLemma
#print axioms QAlgLib.OAA2D.qIdentity
#print axioms QAlgLib.OAA2D.qOp_eq
#print axioms QAlgLib.OAA2D.zeroProj_sandwich
#print axioms QAlgLib.OAA2D.inner_complement
#print axioms QAlgLib.OAA2D.norm_complement
#print axioms QAlgLib.OAA2D.zeroProj_complement
#print axioms QAlgLib.OAA2D.existsUnique_complement
#print axioms QAlgLib.OAA2D.act_adjoint_good
#print axioms QAlgLib.OAA2D.act_adjoint_perp

#print axioms QAlgLib.OAA2D.setup_holds
#print axioms QAlgLib.OAA2D.not_setup_zero
#print axioms QAlgLib.OAA2D.norm_of_split
#print axioms QAlgLib.OAA2D.zeroProj_eq_measProj
#print axioms QAlgLib.OAA2D.prob_zero
#print axioms QAlgLib.OAA2D.forall_needed
#print axioms QAlgLib.OAA2D.block_eq
#print axioms QAlgLib.OAA2D.isBlockEncoding
#print axioms QAlgLib.OAA2D.amplitude_constant
