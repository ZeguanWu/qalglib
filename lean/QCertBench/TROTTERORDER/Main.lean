import QCertBench.TROTTERORDER.Theorem9

/-!
# TROTTERORDER: the main theorem

`statement : Statement`: CSTWZ Theorem 8 (`theorem8`), Theorem 9 as printed (`theorem9`), and
Theorem 9 for the operators of Theorem 8 (`orderConditions`).
-/

namespace QCertBench.TROTTERORDER

/-- **The statement of item TROTTERORDER.** -/
theorem statement : Statement :=
  ⟨theorem8, theorem9, orderConditions⟩

end QCertBench.TROTTERORDER
