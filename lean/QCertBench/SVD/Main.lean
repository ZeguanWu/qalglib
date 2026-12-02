import QCertBench.SVD.Eigen

/-!
# SVD: main theorem

`statement : Statement`: the singular value decomposition, after Nielsen–Chuang (`NC`, 10th
Anniversary Edition) §2.1.10, Corollary 2.4, and de Wolf (`dW`, arXiv:1907.09415v6)
Appendix A.5. The claims `MatrixForm` and `OuterProduct` are proved in `QCertBench.SVD.Basic`
(NC's route through the polar decomposition, Theorem 2.3, and dW's derivation), and
`Eigenvalues` in `QCertBench.SVD.Eigen`.
-/

namespace QCertBench.SVD

/-- The statement of item `SVD`. -/
theorem statement : Statement :=
  ⟨matrixForm_claim, outerProduct_claim, eigenvalues_claim⟩

end QCertBench.SVD
