import QCertBench.BEPROD.Basic

/-!
# BEPROD: the main theorem

`statement : Statement` for item `BEPROD` (`items/BEPROD/ITEM.md`): GSLW (arXiv:1806.01838v1) Lemma 53
with the error its proof's inequality gives, the printed error under `‖B‖ ≤ β`, the first equality of
its proof, Lemma 54 and Corollary 55.
-/

namespace QCertBench.BEPROD

/-- The statement of item `BEPROD`. -/
theorem statement : Statement :=
  ⟨lemma53, lemma53Printed, blockProduct, lemma54, corollary55⟩

end QCertBench.BEPROD
