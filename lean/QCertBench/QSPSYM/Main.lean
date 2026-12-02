import QCertBench.QSPSYM.Thm16

/-!
# QSPSYM: the main theorem

Dong–Lin–Tong (arXiv:2204.05955v2) Appendix B: Theorem 15, Theorem 16 and the steps (B5)–(B9) of
Theorem 16's proof, as frozen in `QCertBench.QSPSYM.Statement`. The symmetric phases of Theorem 15
are proved along Wang–Dong–Lin (arXiv:2110.04993v2) Lemmas 13–14 (`sym_exists`).
-/

namespace QCertBench.QSPSYM

/-- **The statement of item `QSPSYM`.** -/
theorem statement : Statement :=
  ⟨theorem15, theorem16, eqB5, eqB6, eqB7, eqB9⟩

end QCertBench.QSPSYM
