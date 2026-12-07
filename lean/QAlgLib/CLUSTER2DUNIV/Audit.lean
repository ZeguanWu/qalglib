import QAlgLib.CLUSTER2DUNIV.Main
import QAlgLib.CLUSTER2DUNIV.Sanity

/-!
# CLUSTER2DUNIV: axiom audit

Prints the axioms of the main theorem, of its seven claims, of the key lemmas, and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2).
-/

#print axioms QAlgLib.CLUSTER2DUNIV.statement
#print axioms QAlgLib.CLUSTER2DUNIV.concatenation
#print axioms QAlgLib.CLUSTER2DUNIV.concatOutput
#print axioms QAlgLib.CLUSTER2DUNIV.sideBySide
#print axioms QAlgLib.CLUSTER2DUNIV.removal
#print axioms QAlgLib.CLUSTER2DUNIV.printedRelations
#print axioms QAlgLib.CLUSTER2DUNIV.propagation
#print axioms QAlgLib.CLUSTER2DUNIV.readout
#print axioms QAlgLib.CLUSTER2DUNIV.liftOp_gOp
#print axioms QAlgLib.CLUSTER2DUNIV.vact_liftOp_prod
#print axioms QAlgLib.CLUSTER2DUNIV.cross_sum
#print axioms QAlgLib.CLUSTER2DUNIV.cnot_step
#print axioms QAlgLib.CLUSTER2DUNIV.Sanity.concatenation_hypotheses
#print axioms QAlgLib.CLUSTER2DUNIV.Sanity.wire_realizes
#print axioms QAlgLib.CLUSTER2DUNIV.Sanity.concatOutput_hypotheses
#print axioms QAlgLib.CLUSTER2DUNIV.Sanity.sideBySide_hypotheses
#print axioms QAlgLib.CLUSTER2DUNIV.Sanity.removal_hypotheses
#print axioms QAlgLib.CLUSTER2DUNIV.Sanity.seqGate_sections
#print axioms QAlgLib.CLUSTER2DUNIV.Sanity.appA_counterexample
