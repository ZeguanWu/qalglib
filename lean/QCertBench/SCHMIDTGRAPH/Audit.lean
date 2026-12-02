import QCertBench.SCHMIDTGRAPH.Main
import QCertBench.SCHMIDTGRAPH.Sanity

/-!
# SCHMIDTGRAPH: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.SCHMIDTGRAPH.statement
#print axioms QCertBench.SCHMIDTGRAPH.reducedStateB
#print axioms QCertBench.SCHMIDTGRAPH.stabilizerSum
#print axioms QCertBench.SCHMIDTGRAPH.projectorForm
#print axioms QCertBench.SCHMIDTGRAPH.basisForm
#print axioms QCertBench.SCHMIDTGRAPH.rangeSpan
#print axioms QCertBench.SCHMIDTGRAPH.flatSpectrum
#print axioms QCertBench.SCHMIDTGRAPH.schmidtRank
#print axioms QCertBench.SCHMIDTGRAPH.stabilizerRank
#print axioms QCertBench.SCHMIDTGRAPH.graphState_join
#print axioms QCertBench.SCHMIDTGRAPH.braL_graphState
#print axioms QCertBench.SCHMIDTGRAPH.braR_graphState
#print axioms QCertBench.SCHMIDTGRAPH.sum_eq_ker_smul
#print axioms QCertBench.SCHMIDTGRAPH.finrank_range_projSum
#print axioms QCertBench.SCHMIDTGRAPH.ptraceR_splitStab
#print axioms QCertBench.SCHMIDTGRAPH.mul_image_stabA
#print axioms QCertBench.SCHMIDTGRAPH.isDensity_rhoA
