import QCertBench.SIGNALSHIFT.ZShift
import QCertBench.SIGNALSHIFT.Rules
import QCertBench.SIGNALSHIFT.Depth
import QCertBench.SIGNALSHIFT.Sound

/-!
# SIGNALSHIFT: the statement

`statement : Statement`: DKP07 Eq. (6) (`zShift`), the rules `⇒_S` (`rules`), no Z-dependency left
(`noZDependency`) and BK09 Theorem 5.1 (`depthMonotone`). The soundness of signal shifting is the
helper `signalShift_sound` (`QCertBench.SIGNALSHIFT.Sound`), outside the statement.
-/

namespace QCertBench.SIGNALSHIFT

universe u

/-- **The statement of item `SIGNALSHIFT`.** -/
theorem statement : Statement.{u} :=
  ⟨zShift, rules, noZDependency, depthMonotone⟩

end QCertBench.SIGNALSHIFT
