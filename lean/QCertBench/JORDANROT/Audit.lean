import QCertBench.JORDANROT.Main
import QCertBench.JORDANROT.Sanity

/-!
# JORDANROT: axiom audit

Prints the axioms the main theorem depends on, then those of the proof's main steps, the lemmas for
later items (`Blocks.lean`) and the sanity checks. Accepted code may use only `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.JORDANROT.statement

#print axioms QCertBench.JORDANROT.oneDim_act
#print axioms QCertBench.JORDANROT.rotation_of_pair
#print axioms QCertBench.JORDANROT.isRotationBlock
#print axioms QCertBench.JORDANROT.exists_block_eigenvector
#print axioms QCertBench.JORDANROT.hasEigenvalue_iff

#print axioms QCertBench.JORDANROT.reflProd_of_eigen
#print axioms QCertBench.JORDANROT.isJordanDecomposition_symm
#print axioms QCertBench.JORDANROT.refl_inner_line
#print axioms QCertBench.JORDANROT.szegedy_row
#print axioms QCertBench.JORDANROT.rotation_other_order
#print axioms QCertBench.JORDANROT.eigenvector_block

#print axioms QCertBench.JORDANROT.neg_mul_neg_refl
#print axioms QCertBench.JORDANROT.exists_refl_of_selfAdjoint
#print axioms QCertBench.JORDANROT.example_reflProd_apply
#print axioms QCertBench.JORDANROT.example_hasEigenvalue_iff
#print axioms QCertBench.JORDANROT.example_angle
#print axioms QCertBench.JORDANROT.example_angle_eigenvalue
