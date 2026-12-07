import QAlgLib.PATCOMPOSE.Main
import QAlgLib.PATCOMPOSE.Sanity

/-!
# PATCOMPOSE: axiom audit

Prints the axioms of the main theorem, of its two parts, of the key lemmas, and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2).
-/

#print axioms QAlgLib.PATCOMPOSE.statement
#print axioms QAlgLib.PATCOMPOSE.branches
#print axioms QAlgLib.PATCOMPOSE.compositionality
#print axioms QAlgLib.PATCOMPOSE.run_frame
#print axioms QAlgLib.PATCOMPOSE.run_preps
#print axioms QAlgLib.PATCOMPOSE.run_congr
#print axioms QAlgLib.PATCOMPOSE.implicitPrep_compose
#print axioms QAlgLib.PATCOMPOSE.branchMap_compose
#print axioms QAlgLib.PATCOMPOSE.outcomesEquiv
#print axioms QAlgLib.PATCOMPOSE.realize_compose
#print axioms QAlgLib.PATCOMPOSE.sum_branchMat_compose
#print axioms QAlgLib.PATCOMPOSE.Sanity.hypotheses_hold
#print axioms QAlgLib.PATCOMPOSE.Sanity.composite_valid
#print axioms QAlgLib.PATCOMPOSE.Sanity.compose_ofPrinted
#print axioms QAlgLib.PATCOMPOSE.Sanity.tensor_example
#print axioms QAlgLib.PATCOMPOSE.Sanity.castOp_self
