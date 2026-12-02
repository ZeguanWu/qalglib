import QCertBench.CKSCHEB.Lemma14
import QCertBench.CKSCHEB.Theorem4

/-!
# CKSCHEB: the main theorem

`QCertBench.CKSCHEB.statement : Statement`: `CKS` (arXiv:1511.02306v2) Lemma 14, (73), and Theorem 4's query part in
uses of `𝒫_B`, `U` and `V` (Corollary 10 with the Chebyshev approximation and the walk). No hypothesis beyond those of
the frozen claims.
-/

namespace QCertBench.CKSCHEB

universe v

/-- **The main theorem of item CKSCHEB**: `Statement`. -/
theorem statement : Statement.{v} :=
  ⟨lemma14, eq73, theorem4⟩

end QCertBench.CKSCHEB
