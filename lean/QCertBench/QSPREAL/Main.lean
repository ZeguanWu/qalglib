import QCertBench.QSPREAL.Cheb
import QCertBench.QSPREAL.Cor10

/-!
# QSPREAL: the main theorem

Assembled from `relation16`, `conversion`, `corollary8`, `corollary8Values` (`Convert.lean`),
`lemma9` (`Cheb.lean`) and `corollary10` (`Cor10.lean`).
-/

namespace QCertBench.QSPREAL

/-- The statement of item `QSPREAL`. -/
theorem statement : Statement :=
  ⟨relation16, conversion, corollary8, corollary8Values, lemma9, corollary10⟩

end QCertBench.QSPREAL
