import QCertBench.CKSFOURIER.Theorem3
import QCertBench.CKSFOURIER.Lemma8
import QCertBench.QLSFROMAPPROX.Main

/-!
# CKSFOURIER: the main theorem

`QCertBench.CKSFOURIER.statement : Statement`: CKS (arXiv:1511.02306v2) Theorem 3 for an exact simulation box, from
item QLSFROMAPPROX's Corollary 10 and the case `f(x) = 1/x` (its `statement`, accepted) and item FOURIER1X's Lemma 11,
and Lemma 8's identity. No hypothesis beyond those of the frozen claims.
-/

namespace QCertBench.CKSFOURIER

universe v

/-- **The main theorem of item CKSFOURIER**: `Statement`. -/
theorem statement : Statement.{v} :=
  ⟨theorem3_of QLSFROMAPPROX.statement.{v}.2.1 QLSFROMAPPROX.statement.{v}.2.2, lemma8⟩

end QCertBench.CKSFOURIER
