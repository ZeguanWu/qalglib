import QCertBench.BOUCHET.Core

/-!
# BOUCHET: the main theorem

`QCertBench.BOUCHET.statement : Statement`: VDD04b (arXiv:quant-ph/0405023v2) Eqs. (2)–(5) and
HDERVB06 (arXiv:quant-ph/0602096v1) Eqs. (61)–(64), in the binary picture: the local symplectic
condition, (2) ⇔ (3) ⇔ (4) ⇔ (64), the reduction to (4)–(5), and the solution space.
-/

namespace QCertBench.BOUCHET

universe u

/-- **The main theorem of item BOUCHET.** -/
theorem statement : Statement.{u} :=
  ⟨localSymplectic, genEquiv, systemForm, reduction, solutionSpace⟩

end QCertBench.BOUCHET
