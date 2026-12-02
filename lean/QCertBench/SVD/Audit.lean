import QCertBench.SVD.Main
import QCertBench.SVD.Sanity

/-!
# SVD: axiom audit

Prints the axioms of the main theorem and of its three parts, of the route lemmas
`exists_polar` (NC Theorem 2.3) and `exists_outer_pos` (dW A.5), and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md,
hard rule 2).
-/

#print axioms QCertBench.SVD.statement
#print axioms QCertBench.SVD.matrixForm_claim
#print axioms QCertBench.SVD.outerProduct_claim
#print axioms QCertBench.SVD.eigenvalues_claim
#print axioms QCertBench.SVD.exists_polar
#print axioms QCertBench.SVD.exists_outer_pos
#print axioms QCertBench.SVD.outer_self
#print axioms QCertBench.SVD.eigenvalues_hyps_nil2
#print axioms QCertBench.SVD.eigenvalues_hyps_row12
#print axioms QCertBench.SVD.eigenvalues_hyps_zero
#print axioms QCertBench.SVD.eigenvalues_hyps_diagonal
#print axioms QCertBench.SVD.eigenvalues_hyps_all
#print axioms QCertBench.SVD.eigenvalues_nil2
#print axioms QCertBench.SVD.singularValues_nil2
