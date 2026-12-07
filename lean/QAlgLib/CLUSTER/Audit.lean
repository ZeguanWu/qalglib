import QAlgLib.CLUSTER.Main
import QAlgLib.CLUSTER.Sanity

/-!
# CLUSTER: axiom audit

Prints the axioms of the main theorem, of its seven parts, and of the checks in `Sanity.lean`.
Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.CLUSTER.statement
#print axioms QAlgLib.CLUSTER.lattice_claim
#print axioms QAlgLib.CLUSTER.entangler_claim
#print axioms QAlgLib.CLUSTER.conjugations_claim
#print axioms QAlgLib.CLUSTER.clusterStabilizer_claim
#print axioms QAlgLib.CLUSTER.uniqueness_claim
#print axioms QAlgLib.CLUSTER.phaseFlips_claim
#print axioms QAlgLib.CLUSTER.bridge_claim
#print axioms QAlgLib.CLUSTER.clusterState_chain3
#print axioms QAlgLib.CLUSTER.isCluster_chain3
#print axioms QAlgLib.CLUSTER.entangler_chain3
#print axioms QAlgLib.CLUSTER.clusterEqs_flip1
#print axioms QAlgLib.CLUSTER.flip1_state_ne_zero
#print axioms QAlgLib.CLUSTER.isCluster_patch
#print axioms QAlgLib.CLUSTER.patch_latticePairs
#print axioms QAlgLib.CLUSTER.not_isCluster_gap
