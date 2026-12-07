import QAlgLib.JORDAN.Main
import QAlgLib.JORDAN.Sanity

/-!
# JORDAN: axiom audit

Prints the axioms the main theorem depends on, then those of the proof's main steps, the lemmas
for later items (`Blocks.lean`) and the sanity checks. Accepted code may use only `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.JORDAN.statement

#print axioms QAlgLib.JORDAN.exists_blocks
#print axioms QAlgLib.JORDAN.exists_block
#print axioms QAlgLib.JORDAN.isBlock_pair
#print axioms QAlgLib.JORDAN.exists_unit_eigenvector

#print axioms QAlgLib.JORDAN.oneDim_cases
#print axioms QAlgLib.JORDAN.angle_apply
#print axioms QAlgLib.JORDAN.pqp_eigen
#print axioms QAlgLib.JORDAN.angle_basis
#print axioms QAlgLib.JORDAN.angle_span

#print axioms QAlgLib.JORDAN.matrix_isStarProjection
#print axioms QAlgLib.JORDAN.example_decomposition
#print axioms QAlgLib.JORDAN.example_needs_two_dim
#print axioms QAlgLib.JORDAN.orthogonal_lines
