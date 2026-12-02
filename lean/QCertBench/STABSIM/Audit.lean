import QCertBench.STABSIM.Main
import QCertBench.STABSIM.Sanity

/-!
# STABSIM: axiom audit

Prints the axioms the main theorem (`statement2`, the target) and the first statement depend on, then
those of their parts and of the sanity checks.
Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.STABSIM.statement2
#print axioms QCertBench.STABSIM.statement

#print axioms QCertBench.STABSIM.tableauBits
#print axioms QCertBench.STABSIM.initialTableau
#print axioms QCertBench.STABSIM.symplecticCommutation
#print axioms QCertBench.STABSIM.rowsum_claim
#print axioms QCertBench.STABSIM.gateUpdates
#print axioms QCertBench.STABSIM.gottesmanKnill
#print axioms QCertBench.STABSIM.measurementCases
#print axioms QCertBench.STABSIM.proposition3
#print axioms QCertBench.STABSIM.costs

#print axioms QCertBench.STABSIM.examples_agree
#print axioms QCertBench.STABSIM.circHPPH_outputs
#print axioms QCertBench.STABSIM.example_costs
#print axioms QCertBench.STABSIM.rows_not_generate
#print axioms QCertBench.STABSIM.odd_rowsum_call
