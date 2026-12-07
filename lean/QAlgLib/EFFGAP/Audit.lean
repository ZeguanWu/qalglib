import QAlgLib.EFFGAP.Main
import QAlgLib.EFFGAP.Sanity

/-!
# EFFGAP: axiom audit

Prints the axioms the main theorem depends on, then those of the proof's main steps, and of the sanity
checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.EFFGAP.statement

#print axioms QAlgLib.EFFGAP.smallPhase_bound
#print axioms QAlgLib.EFFGAP.lmr_bound
#print axioms QAlgLib.EFFGAP.two_inner_eq
#print axioms QAlgLib.EFFGAP.norm_sub_le
#print axioms QAlgLib.EFFGAP.exists_phaseEigenbasis
#print axioms QAlgLib.EFFGAP.smallPhaseProj_eq_lmrProj
#print axioms QAlgLib.EFFGAP.mon18Proj_eq

#print axioms QAlgLib.EFFGAP.not_bound_of_neg
#print axioms QAlgLib.EFFGAP.not_mon18_bound_of_neg
#print axioms QAlgLib.EFFGAP.example_tight
#print axioms QAlgLib.EFFGAP.smallPhaseSpace_reflProd_swap
#print axioms QAlgLib.EFFGAP.smallPhaseProj_of_pi_le
#print axioms QAlgLib.EFFGAP.theta_zero
#print axioms QAlgLib.EFFGAP.display_false
