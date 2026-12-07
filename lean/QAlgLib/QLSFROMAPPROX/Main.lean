import QAlgLib.QLSFROMAPPROX.Prop9
import QAlgLib.QLSFROMAPPROX.Cor10
import QAlgLib.QLSFROMAPPROX.InvCase

/-!
# QLSFROMAPPROX: the main theorem

`QAlgLib.QLSFROMAPPROX.statement : Statement`: `CKS` (arXiv:1511.02306v2) §2.2, Proposition 9, Corollary 10 with
Lemma 7's algorithm (item LCUNONUNIT's `statement`, its worst-case sentence by Markov's inequality, R7), and the case
`f(x) = 1/x`. No hypothesis beyond those of the frozen claims.
-/

namespace QAlgLib.QLSFROMAPPROX

universe v

/-- **The main theorem of item QLSFROMAPPROX**: `Statement`. -/
theorem statement : Statement.{v} :=
  ⟨prop9, cor10, invCase⟩

end QAlgLib.QLSFROMAPPROX
