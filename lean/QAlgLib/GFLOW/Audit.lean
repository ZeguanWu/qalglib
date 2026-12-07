import QAlgLib.GFLOW.Main
import QAlgLib.GFLOW.Sanity

/-!
# GFLOW: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.GFLOW.statement
#print axioms QAlgLib.GFLOW.gflowRunnable
#print axioms QAlgLib.GFLOW.gflowBranchMaps
#print axioms QAlgLib.GFLOW.gflowDeterministic
#print axioms QAlgLib.GFLOW.gflowEmbedding
#print axioms QAlgLib.GFLOW.branchMap_gflowPattern
#print axioms QAlgLib.GFLOW.run_gblocks
#print axioms QAlgLib.GFLOW.run_gflowCmds
#print axioms QAlgLib.GFLOW.corr_cancel
#print axioms QAlgLib.GFLOW.entPrep_flipSet
#print axioms QAlgLib.GFLOW.star_ketPlane_YZ
#print axioms QAlgLib.GFLOW.step_M_braSt_YZ
#print axioms QAlgLib.GFLOW.braSt_eq_gflowMap
#print axioms QAlgLib.GFLOW.gflowPattern_split
#print axioms QAlgLib.GFLOW.Sanity.line_isGFlow
#print axioms QAlgLib.GFLOW.Sanity.line_order
#print axioms QAlgLib.GFLOW.Sanity.point_isGFlow
#print axioms QAlgLib.GFLOW.Sanity.edge_noGFlow
#print axioms QAlgLib.GFLOW.Sanity.edge_printed
#print axioms QAlgLib.GFLOW.Sanity.inputs_outputs
