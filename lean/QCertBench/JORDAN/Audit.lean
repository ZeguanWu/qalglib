import QCertBench.JORDAN.Main
import QCertBench.JORDAN.Sanity

/-!
# JORDAN: axiom audit

Prints the axioms the main theorem depends on, then those of the proof's main steps, the lemmas
for later items (`Blocks.lean`) and the sanity checks. Accepted code may use only `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.JORDAN.statement

#print axioms QCertBench.JORDAN.exists_blocks
#print axioms QCertBench.JORDAN.exists_block
#print axioms QCertBench.JORDAN.isBlock_pair
#print axioms QCertBench.JORDAN.exists_unit_eigenvector

#print axioms QCertBench.JORDAN.oneDim_cases
#print axioms QCertBench.JORDAN.angle_apply
#print axioms QCertBench.JORDAN.pqp_eigen
#print axioms QCertBench.JORDAN.angle_basis
#print axioms QCertBench.JORDAN.angle_span

#print axioms QCertBench.JORDAN.matrix_isStarProjection
#print axioms QCertBench.JORDAN.example_decomposition
#print axioms QCertBench.JORDAN.example_needs_two_dim
#print axioms QCertBench.JORDAN.orthogonal_lines
