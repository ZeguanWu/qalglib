import QCertBench.MPFSIM.Accumulate

/-!
# MPFSIM: the main theorem

LKW19 (arXiv:1907.11679v2) Theorem 2's proof, p. 4: (13) proved, (14) conditional on
`TaylorOrder` (the cited step MPF-2), (15), (16), and Theorem 2's error bound
`‖U_k^r(t/r) − e^{−itH}‖ ≤ ε`, conditional on `TaylorOrder`. Theorem 2's success probability and
counts are not stated (`ITEM.md`, R1).
-/

namespace QCertBench.MPFSIM

/-- **The statement of item MPFSIM.** -/
theorem statement : Statement :=
  ⟨eq13, eq14, eq15, eq16, simulation⟩

end QCertBench.MPFSIM
