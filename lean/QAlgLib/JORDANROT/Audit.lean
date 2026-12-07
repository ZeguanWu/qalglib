import QAlgLib.JORDANROT.Main
import QAlgLib.JORDANROT.Sanity

/-!
# JORDANROT: axiom audit

Prints the axioms the main theorem depends on, then those of the proof's main steps, the lemmas for
later items (`Blocks.lean`) and the sanity checks. Accepted code may use only `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.JORDANROT.statement

#print axioms QAlgLib.JORDANROT.oneDim_act
#print axioms QAlgLib.JORDANROT.rotation_of_pair
#print axioms QAlgLib.JORDANROT.isRotationBlock
#print axioms QAlgLib.JORDANROT.exists_block_eigenvector
#print axioms QAlgLib.JORDANROT.hasEigenvalue_iff

#print axioms QAlgLib.JORDANROT.reflProd_of_eigen
#print axioms QAlgLib.JORDANROT.isJordanDecomposition_symm
#print axioms QAlgLib.JORDANROT.refl_inner_line
#print axioms QAlgLib.JORDANROT.szegedy_row
#print axioms QAlgLib.JORDANROT.rotation_other_order
#print axioms QAlgLib.JORDANROT.eigenvector_block

#print axioms QAlgLib.JORDANROT.neg_mul_neg_refl
#print axioms QAlgLib.JORDANROT.exists_refl_of_selfAdjoint
#print axioms QAlgLib.JORDANROT.example_reflProd_apply
#print axioms QAlgLib.JORDANROT.example_hasEigenvalue_iff
#print axioms QAlgLib.JORDANROT.example_angle
#print axioms QAlgLib.JORDANROT.example_angle_eigenvalue
