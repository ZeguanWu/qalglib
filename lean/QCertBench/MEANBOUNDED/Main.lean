import QCertBench.MEANBOUNDED.Theorem5

/-!
# MEANBOUNDED: the main theorem

`statement : Statement`: Montanaro (arXiv:1504.06987v3) Theorem 3 (`meanBounded`, block `meanbounded`),
Lemma 4 (`meanL2`, block `meanl2`) and Theorem 5 (`meanVar`, block `meanvar`), in the code model.
-/

namespace QCertBench.MEANBOUNDED

/-- **The combined item's statement**: one claim per block. -/
theorem statement : Statement :=
  ⟨meanBounded, meanL2, meanVar⟩

end QCertBench.MEANBOUNDED
