import QCertBench.FLOW.Main
import QCertBench.FLOW.Sanity

/-!
# FLOW: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.FLOW.statement
#print axioms QCertBench.FLOW.orderExists
#print axioms QCertBench.FLOW.flowRunnable
#print axioms QCertBench.FLOW.flowBranchMaps
#print axioms QCertBench.FLOW.flowDeterministic
#print axioms QCertBench.FLOW.flowEmbedding
#print axioms QCertBench.FLOW.branchMap_flowPattern
#print axioms QCertBench.FLOW.run_blocks
#print axioms QCertBench.FLOW.run_prep_ent
#print axioms QCertBench.FLOW.Bst_eq_flowMap
#print axioms QCertBench.FLOW.corr_cancel
#print axioms QCertBench.FLOW.step_M_Bst
#print axioms QCertBench.FLOW.flowPattern_split
#print axioms QCertBench.FLOW.Sanity.jGraph_isFlow
#print axioms QCertBench.FLOW.Sanity.line_isFlow
#print axioms QCertBench.FLOW.Sanity.fig2_noFlow
#print axioms QCertBench.FLOW.Sanity.jGraph_qubitCmds
