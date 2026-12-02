import QCertBench.CHEBTRUNC.Interp

/-!
# CHEBTRUNC — main theorem

ATAP Theorems 8.1 and 8.2, with no hypothesis beyond the frozen statement's.
-/

namespace QCertBench.CHEBTRUNC

/-- **ATAP Theorems 8.1–8.2** (the frozen `Statement`). -/
theorem statement : Statement := ⟨theorem81, theorem82⟩

end QCertBench.CHEBTRUNC
