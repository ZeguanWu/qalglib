import QAlgLib.FLOW.Main
import QAlgLib.FLOW.Sanity

/-!
# FLOW: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.FLOW.statement
#print axioms QAlgLib.FLOW.orderExists
#print axioms QAlgLib.FLOW.flowRunnable
#print axioms QAlgLib.FLOW.flowBranchMaps
#print axioms QAlgLib.FLOW.flowDeterministic
#print axioms QAlgLib.FLOW.flowEmbedding
#print axioms QAlgLib.FLOW.branchMap_flowPattern
#print axioms QAlgLib.FLOW.run_blocks
#print axioms QAlgLib.FLOW.run_prep_ent
#print axioms QAlgLib.FLOW.Bst_eq_flowMap
#print axioms QAlgLib.FLOW.corr_cancel
#print axioms QAlgLib.FLOW.step_M_Bst
#print axioms QAlgLib.FLOW.flowPattern_split
#print axioms QAlgLib.FLOW.Sanity.jGraph_isFlow
#print axioms QAlgLib.FLOW.Sanity.line_isFlow
#print axioms QAlgLib.FLOW.Sanity.fig2_noFlow
#print axioms QAlgLib.FLOW.Sanity.jGraph_qubitCmds
