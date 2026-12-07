import QAlgLib.STABSIM.Main
import QAlgLib.STABSIM.Sanity

/-!
# STABSIM: axiom audit

Prints the axioms the main theorem (`statement2`, the target) and the first statement depend on, then
those of their parts and of the sanity checks.
Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.STABSIM.statement2
#print axioms QAlgLib.STABSIM.statement

#print axioms QAlgLib.STABSIM.tableauBits
#print axioms QAlgLib.STABSIM.initialTableau
#print axioms QAlgLib.STABSIM.symplecticCommutation
#print axioms QAlgLib.STABSIM.rowsum_claim
#print axioms QAlgLib.STABSIM.gateUpdates
#print axioms QAlgLib.STABSIM.gottesmanKnill
#print axioms QAlgLib.STABSIM.measurementCases
#print axioms QAlgLib.STABSIM.proposition3
#print axioms QAlgLib.STABSIM.costs

#print axioms QAlgLib.STABSIM.examples_agree
#print axioms QAlgLib.STABSIM.circHPPH_outputs
#print axioms QAlgLib.STABSIM.example_costs
#print axioms QAlgLib.STABSIM.rows_not_generate
#print axioms QAlgLib.STABSIM.odd_rowsum_call
