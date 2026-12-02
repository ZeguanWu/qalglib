import QCertBench.CLUSTER2DUNIV.Main
import QCertBench.CLUSTER2DUNIV.Sanity

/-!
# CLUSTER2DUNIV: axiom audit

Prints the axioms of the main theorem, of its seven claims, of the key lemmas, and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2).
-/

#print axioms QCertBench.CLUSTER2DUNIV.statement
#print axioms QCertBench.CLUSTER2DUNIV.concatenation
#print axioms QCertBench.CLUSTER2DUNIV.concatOutput
#print axioms QCertBench.CLUSTER2DUNIV.sideBySide
#print axioms QCertBench.CLUSTER2DUNIV.removal
#print axioms QCertBench.CLUSTER2DUNIV.printedRelations
#print axioms QCertBench.CLUSTER2DUNIV.propagation
#print axioms QCertBench.CLUSTER2DUNIV.readout
#print axioms QCertBench.CLUSTER2DUNIV.liftOp_gOp
#print axioms QCertBench.CLUSTER2DUNIV.vact_liftOp_prod
#print axioms QCertBench.CLUSTER2DUNIV.cross_sum
#print axioms QCertBench.CLUSTER2DUNIV.cnot_step
#print axioms QCertBench.CLUSTER2DUNIV.Sanity.concatenation_hypotheses
#print axioms QCertBench.CLUSTER2DUNIV.Sanity.wire_realizes
#print axioms QCertBench.CLUSTER2DUNIV.Sanity.concatOutput_hypotheses
#print axioms QCertBench.CLUSTER2DUNIV.Sanity.sideBySide_hypotheses
#print axioms QCertBench.CLUSTER2DUNIV.Sanity.removal_hypotheses
#print axioms QCertBench.CLUSTER2DUNIV.Sanity.seqGate_sections
#print axioms QCertBench.CLUSTER2DUNIV.Sanity.appA_counterexample
