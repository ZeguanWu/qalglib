import QCertBench.OAA2D.Main
import QCertBench.OAA2D.Sanity

/-!
# OAA2D: axiom audit

Prints the axioms the main theorem depends on, then those of the lemmas later items use and of the
sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.OAA2D.statement

#print axioms QCertBench.OAA2D.subspaceLemma
#print axioms QCertBench.OAA2D.qIdentity
#print axioms QCertBench.OAA2D.qOp_eq
#print axioms QCertBench.OAA2D.zeroProj_sandwich
#print axioms QCertBench.OAA2D.inner_complement
#print axioms QCertBench.OAA2D.norm_complement
#print axioms QCertBench.OAA2D.zeroProj_complement
#print axioms QCertBench.OAA2D.existsUnique_complement
#print axioms QCertBench.OAA2D.act_adjoint_good
#print axioms QCertBench.OAA2D.act_adjoint_perp

#print axioms QCertBench.OAA2D.setup_holds
#print axioms QCertBench.OAA2D.not_setup_zero
#print axioms QCertBench.OAA2D.norm_of_split
#print axioms QCertBench.OAA2D.zeroProj_eq_measProj
#print axioms QCertBench.OAA2D.prob_zero
#print axioms QCertBench.OAA2D.forall_needed
#print axioms QCertBench.OAA2D.block_eq
#print axioms QCertBench.OAA2D.isBlockEncoding
#print axioms QCertBench.OAA2D.amplitude_constant
