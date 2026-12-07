import QAlgLib.SCHMIDTGRAPH.Main
import QAlgLib.SCHMIDTGRAPH.Sanity

/-!
# SCHMIDTGRAPH: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.SCHMIDTGRAPH.statement
#print axioms QAlgLib.SCHMIDTGRAPH.reducedStateB
#print axioms QAlgLib.SCHMIDTGRAPH.stabilizerSum
#print axioms QAlgLib.SCHMIDTGRAPH.projectorForm
#print axioms QAlgLib.SCHMIDTGRAPH.basisForm
#print axioms QAlgLib.SCHMIDTGRAPH.rangeSpan
#print axioms QAlgLib.SCHMIDTGRAPH.flatSpectrum
#print axioms QAlgLib.SCHMIDTGRAPH.schmidtRank
#print axioms QAlgLib.SCHMIDTGRAPH.stabilizerRank
#print axioms QAlgLib.SCHMIDTGRAPH.graphState_join
#print axioms QAlgLib.SCHMIDTGRAPH.braL_graphState
#print axioms QAlgLib.SCHMIDTGRAPH.braR_graphState
#print axioms QAlgLib.SCHMIDTGRAPH.sum_eq_ker_smul
#print axioms QAlgLib.SCHMIDTGRAPH.finrank_range_projSum
#print axioms QAlgLib.SCHMIDTGRAPH.ptraceR_splitStab
#print axioms QAlgLib.SCHMIDTGRAPH.mul_image_stabA
#print axioms QAlgLib.SCHMIDTGRAPH.isDensity_rhoA
