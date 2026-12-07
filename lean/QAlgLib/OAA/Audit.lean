import QAlgLib.OAA.Main
import QAlgLib.OAA.Sanity

/-!
# OAA: axiom audit

Prints the axioms the main theorem depends on, then those of the lemmas later items use and of the
sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.OAA.statement

#print axioms QAlgLib.OAA.lemma36
#print axioms QAlgLib.OAA.eqs17to19
#print axioms QAlgLib.OAA.eqs20to21
#print axioms QAlgLib.OAA.eq20
#print axioms QAlgLib.OAA.eq21
#print axioms QAlgLib.OAA.rotation
#print axioms QAlgLib.OAA.act_zpow_planeVec
#print axioms QAlgLib.OAA.setup_iff
#print axioms QAlgLib.OAA.isSplit_iff
#print axioms QAlgLib.OAA.isComplement_iff

#print axioms QAlgLib.OAA.setup_holds
#print axioms QAlgLib.OAA.not_setup_zero
#print axioms QAlgLib.OAA.norm_of_split
#print axioms QAlgLib.OAA.reflR_eq_reflection
#print axioms QAlgLib.OAA.iterS_inv
#print axioms QAlgLib.OAA.iterS_zpow_neg
#print axioms QAlgLib.OAA.same_rotation
#print axioms QAlgLib.OAA.exact_of_angle
#print axioms QAlgLib.OAA.one_round
#print axioms QAlgLib.OAA.forall_needed
