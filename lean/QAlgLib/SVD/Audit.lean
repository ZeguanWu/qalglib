import QAlgLib.SVD.Main
import QAlgLib.SVD.Sanity

/-!
# SVD: axiom audit

Prints the axioms of the main theorem and of its three parts, of the route lemmas
`exists_polar` (NC Theorem 2.3) and `exists_outer_pos` (dW A.5), and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md,
hard rule 2).
-/

#print axioms QAlgLib.SVD.statement
#print axioms QAlgLib.SVD.matrixForm_claim
#print axioms QAlgLib.SVD.outerProduct_claim
#print axioms QAlgLib.SVD.eigenvalues_claim
#print axioms QAlgLib.SVD.exists_polar
#print axioms QAlgLib.SVD.exists_outer_pos
#print axioms QAlgLib.SVD.outer_self
#print axioms QAlgLib.SVD.eigenvalues_hyps_nil2
#print axioms QAlgLib.SVD.eigenvalues_hyps_row12
#print axioms QAlgLib.SVD.eigenvalues_hyps_zero
#print axioms QAlgLib.SVD.eigenvalues_hyps_diagonal
#print axioms QAlgLib.SVD.eigenvalues_hyps_all
#print axioms QAlgLib.SVD.eigenvalues_nil2
#print axioms QAlgLib.SVD.singularValues_nil2
