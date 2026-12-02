import QCertBench.UNIVRESOURCE.Theorem1
import QCertBench.UNIVRESOURCE.Bridge

/-!
# UNIVRESOURCE: the main theorem

`statement` proves the frozen `Statement` (`Statement.lean`) with no hypothesis: VDMB07 Theorem 1 and Corollary 2
(`Theorem1.lean`) and the bridge to item LOCC's bipartite model (`Bridge.lean`).
-/

namespace QCertBench.UNIVRESOURCE

/-- **The statement of item `UNIVRESOURCE`**, proved with no hypothesis. -/
theorem statement : Statement :=
  ⟨theorem1, corollary2, bridge⟩

end QCertBench.UNIVRESOURCE
