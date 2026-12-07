import QAlgLib.GFEUSELESS.Main
import QAlgLib.GFEUSELESS.Sanity

/-!
# GFEUSELESS: axiom audit

Prints the axioms of the main theorem, of its parts, of the main lemmas, and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2).
-/

#print axioms QAlgLib.GFEUSELESS.statement
#print axioms QAlgLib.GFEUSELESS.keyStep
#print axioms QAlgLib.GFEUSELESS.eq1
#print axioms QAlgLib.GFEUSELESS.theorem1
#print axioms QAlgLib.GFEUSELESS.uprob_le
#print axioms QAlgLib.GFEUSELESS.qprob_eq_uprob
#print axioms QAlgLib.GFEUSELESS.norm_sq_branch_le
#print axioms QAlgLib.GFEUSELESS.cprob_trial
#print axioms QAlgLib.GFEUSELESS.cprob_coinSim
#print axioms QAlgLib.GFEUSELESS.time_coinSim
#print axioms QAlgLib.GFEUSELESS.Sanity.isProjMeas_measOp
#print axioms QAlgLib.GFEUSELESS.Sanity.qprob_eq_cprob
#print axioms QAlgLib.GFEUSELESS.Sanity.geomMeasure_bell
#print axioms QAlgLib.GFEUSELESS.Sanity.theorem1_hyps
#print axioms QAlgLib.GFEUSELESS.Sanity.eq1_hyps
#print axioms QAlgLib.GFEUSELESS.Sanity.keyStep_hyps
