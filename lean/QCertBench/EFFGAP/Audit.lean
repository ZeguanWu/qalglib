import QCertBench.EFFGAP.Main
import QCertBench.EFFGAP.Sanity

/-!
# EFFGAP: axiom audit

Prints the axioms the main theorem depends on, then those of the proof's main steps, and of the sanity
checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.EFFGAP.statement

#print axioms QCertBench.EFFGAP.smallPhase_bound
#print axioms QCertBench.EFFGAP.lmr_bound
#print axioms QCertBench.EFFGAP.two_inner_eq
#print axioms QCertBench.EFFGAP.norm_sub_le
#print axioms QCertBench.EFFGAP.exists_phaseEigenbasis
#print axioms QCertBench.EFFGAP.smallPhaseProj_eq_lmrProj
#print axioms QCertBench.EFFGAP.mon18Proj_eq

#print axioms QCertBench.EFFGAP.not_bound_of_neg
#print axioms QCertBench.EFFGAP.not_mon18_bound_of_neg
#print axioms QCertBench.EFFGAP.example_tight
#print axioms QCertBench.EFFGAP.smallPhaseSpace_reflProd_swap
#print axioms QCertBench.EFFGAP.smallPhaseProj_of_pi_le
#print axioms QCertBench.EFFGAP.theta_zero
#print axioms QCertBench.EFFGAP.display_false
