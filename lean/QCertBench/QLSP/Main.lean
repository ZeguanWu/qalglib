import QCertBench.QLSP.Basic

/-!
# QLSP: main theorem

`statement : Statement`: what de Wolf (arXiv:1907.09415v6) §10.1, Lin Lin (arXiv:2201.08309v1)
Eq. (4.36), Dervovic et al. (arXiv:1802.08227v1) Definition 6, Childs–Kothari–Somma
(arXiv:1511.02306v2) Problem 1 and HHL (arXiv:0811.3171v3) App. A say about the QLSP's
definitions: the promise makes `A` invertible (`invertible`), the target is a unit vector
(`targetUnit`), the sources' targets agree (`targetsAgree`), the spectrum condition is
`‖A‖ ≤ 1`, `‖A⁻¹‖ ≤ κ` (`conditionNorm`), and HHL's error convention (`errorConvention`). All are
proved in `QCertBench.QLSP.Basic`.
-/

namespace QCertBench.QLSP

/-- The statement of item `QLSP`. -/
theorem statement : Statement :=
  ⟨invertible, targetUnit, targetsAgree, conditionNorm, errorConvention⟩

end QCertBench.QLSP
