import QCertBench.OAA.Main
import QCertBench.OAA.Sanity

/-!
# OAA: axiom audit

Prints the axioms the main theorem depends on, then those of the lemmas later items use and of the
sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.OAA.statement

#print axioms QCertBench.OAA.lemma36
#print axioms QCertBench.OAA.eqs17to19
#print axioms QCertBench.OAA.eqs20to21
#print axioms QCertBench.OAA.eq20
#print axioms QCertBench.OAA.eq21
#print axioms QCertBench.OAA.rotation
#print axioms QCertBench.OAA.act_zpow_planeVec
#print axioms QCertBench.OAA.setup_iff
#print axioms QCertBench.OAA.isSplit_iff
#print axioms QCertBench.OAA.isComplement_iff

#print axioms QCertBench.OAA.setup_holds
#print axioms QCertBench.OAA.not_setup_zero
#print axioms QCertBench.OAA.norm_of_split
#print axioms QCertBench.OAA.reflR_eq_reflection
#print axioms QCertBench.OAA.iterS_inv
#print axioms QCertBench.OAA.iterS_zpow_neg
#print axioms QCertBench.OAA.same_rotation
#print axioms QCertBench.OAA.exact_of_angle
#print axioms QCertBench.OAA.one_round
#print axioms QCertBench.OAA.forall_needed
