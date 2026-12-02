import QCertBench.PATCOMPOSE.Main
import QCertBench.PATCOMPOSE.Sanity

/-!
# PATCOMPOSE: axiom audit

Prints the axioms of the main theorem, of its two parts, of the key lemmas, and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2).
-/

#print axioms QCertBench.PATCOMPOSE.statement
#print axioms QCertBench.PATCOMPOSE.branches
#print axioms QCertBench.PATCOMPOSE.compositionality
#print axioms QCertBench.PATCOMPOSE.run_frame
#print axioms QCertBench.PATCOMPOSE.run_preps
#print axioms QCertBench.PATCOMPOSE.run_congr
#print axioms QCertBench.PATCOMPOSE.implicitPrep_compose
#print axioms QCertBench.PATCOMPOSE.branchMap_compose
#print axioms QCertBench.PATCOMPOSE.outcomesEquiv
#print axioms QCertBench.PATCOMPOSE.realize_compose
#print axioms QCertBench.PATCOMPOSE.sum_branchMat_compose
#print axioms QCertBench.PATCOMPOSE.Sanity.hypotheses_hold
#print axioms QCertBench.PATCOMPOSE.Sanity.composite_valid
#print axioms QCertBench.PATCOMPOSE.Sanity.compose_ofPrinted
#print axioms QCertBench.PATCOMPOSE.Sanity.tensor_example
#print axioms QCertBench.PATCOMPOSE.Sanity.castOp_self
