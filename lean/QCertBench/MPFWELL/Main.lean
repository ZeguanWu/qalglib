import QCertBench.MPFWELL.Bounds

/-!
# MPFWELL: the statement

LKW19's Theorem 1 as its proof establishes it: (5), (6)–(9) with their bounds, the half-node
solution, the rounding (10), and Theorem 1 for real exponents.
-/

namespace QCertBench.MPFWELL

/-- **The statement of item MPFWELL.** -/
theorem statement : Statement :=
  ⟨eq5, eq9, eq9Bounds, halfNode, eq10, theorem1Real⟩

end QCertBench.MPFWELL
