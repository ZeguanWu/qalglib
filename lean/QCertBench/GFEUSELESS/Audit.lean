import QCertBench.GFEUSELESS.Main
import QCertBench.GFEUSELESS.Sanity

/-!
# GFEUSELESS: axiom audit

Prints the axioms of the main theorem, of its parts, of the main lemmas, and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2).
-/

#print axioms QCertBench.GFEUSELESS.statement
#print axioms QCertBench.GFEUSELESS.keyStep
#print axioms QCertBench.GFEUSELESS.eq1
#print axioms QCertBench.GFEUSELESS.theorem1
#print axioms QCertBench.GFEUSELESS.uprob_le
#print axioms QCertBench.GFEUSELESS.qprob_eq_uprob
#print axioms QCertBench.GFEUSELESS.norm_sq_branch_le
#print axioms QCertBench.GFEUSELESS.cprob_trial
#print axioms QCertBench.GFEUSELESS.cprob_coinSim
#print axioms QCertBench.GFEUSELESS.time_coinSim
#print axioms QCertBench.GFEUSELESS.Sanity.isProjMeas_measOp
#print axioms QCertBench.GFEUSELESS.Sanity.qprob_eq_cprob
#print axioms QCertBench.GFEUSELESS.Sanity.geomMeasure_bell
#print axioms QCertBench.GFEUSELESS.Sanity.theorem1_hyps
#print axioms QCertBench.GFEUSELESS.Sanity.eq1_hyps
#print axioms QCertBench.GFEUSELESS.Sanity.keyStep_hyps
