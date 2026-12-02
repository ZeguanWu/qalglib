import QCertBench.CENTRALPATH.CentralPath
import QCertBench.CENTRALPATH.Algorithm

/-!
# CENTRALPATH: the main theorem

`statement : Statement`, the frozen statement of `QCertBench.CENTRALPATH.Statement`: RTV Part II,
Ch. 5–6 (revised edition, Springer 2006) for LO in QDLBM24's dual form, with the corrected iteration
count of Theorem II.25.
-/

namespace QCertBench.CENTRALPATH

/-- The item's main theorem. -/
theorem statement : Statement :=
  ⟨centralPath, dualCenter, newtonStep, feasibleStep, quadraticConvergence, dualityGap,
    proximityAfterUpdate, barrierUpdateCount, fullNewtonAlgorithm⟩

end QCertBench.CENTRALPATH
