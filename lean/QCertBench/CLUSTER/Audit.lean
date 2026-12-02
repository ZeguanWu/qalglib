import QCertBench.CLUSTER.Main
import QCertBench.CLUSTER.Sanity

/-!
# CLUSTER: axiom audit

Prints the axioms of the main theorem, of its seven parts, and of the checks in `Sanity.lean`.
Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.CLUSTER.statement
#print axioms QCertBench.CLUSTER.lattice_claim
#print axioms QCertBench.CLUSTER.entangler_claim
#print axioms QCertBench.CLUSTER.conjugations_claim
#print axioms QCertBench.CLUSTER.clusterStabilizer_claim
#print axioms QCertBench.CLUSTER.uniqueness_claim
#print axioms QCertBench.CLUSTER.phaseFlips_claim
#print axioms QCertBench.CLUSTER.bridge_claim
#print axioms QCertBench.CLUSTER.clusterState_chain3
#print axioms QCertBench.CLUSTER.isCluster_chain3
#print axioms QCertBench.CLUSTER.entangler_chain3
#print axioms QCertBench.CLUSTER.clusterEqs_flip1
#print axioms QCertBench.CLUSTER.flip1_state_ne_zero
#print axioms QCertBench.CLUSTER.isCluster_patch
#print axioms QCertBench.CLUSTER.patch_latticePairs
#print axioms QCertBench.CLUSTER.not_isCluster_gap
