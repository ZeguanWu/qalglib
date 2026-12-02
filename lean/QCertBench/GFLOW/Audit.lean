import QCertBench.GFLOW.Main
import QCertBench.GFLOW.Sanity

/-!
# GFLOW: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.GFLOW.statement
#print axioms QCertBench.GFLOW.gflowRunnable
#print axioms QCertBench.GFLOW.gflowBranchMaps
#print axioms QCertBench.GFLOW.gflowDeterministic
#print axioms QCertBench.GFLOW.gflowEmbedding
#print axioms QCertBench.GFLOW.branchMap_gflowPattern
#print axioms QCertBench.GFLOW.run_gblocks
#print axioms QCertBench.GFLOW.run_gflowCmds
#print axioms QCertBench.GFLOW.corr_cancel
#print axioms QCertBench.GFLOW.entPrep_flipSet
#print axioms QCertBench.GFLOW.star_ketPlane_YZ
#print axioms QCertBench.GFLOW.step_M_braSt_YZ
#print axioms QCertBench.GFLOW.braSt_eq_gflowMap
#print axioms QCertBench.GFLOW.gflowPattern_split
#print axioms QCertBench.GFLOW.Sanity.line_isGFlow
#print axioms QCertBench.GFLOW.Sanity.line_order
#print axioms QCertBench.GFLOW.Sanity.point_isGFlow
#print axioms QCertBench.GFLOW.Sanity.edge_noGFlow
#print axioms QCertBench.GFLOW.Sanity.edge_printed
#print axioms QCertBench.GFLOW.Sanity.inputs_outputs
