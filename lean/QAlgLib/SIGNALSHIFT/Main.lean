import QAlgLib.SIGNALSHIFT.ZShift
import QAlgLib.SIGNALSHIFT.Rules
import QAlgLib.SIGNALSHIFT.Depth
import QAlgLib.SIGNALSHIFT.Sound

/-!
# SIGNALSHIFT: the statement

`statement : Statement`: DKP07 Eq. (6) (`zShift`), the rules `⇒_S` (`rules`), no Z-dependency left
(`noZDependency`) and BK09 Theorem 5.1 (`depthMonotone`). The soundness of signal shifting is the
helper `signalShift_sound` (`QAlgLib.SIGNALSHIFT.Sound`), outside the statement.
-/

namespace QAlgLib.SIGNALSHIFT

universe u

/-- **The statement of item `SIGNALSHIFT`.** -/
theorem statement : Statement.{u} :=
  ⟨zShift, rules, noZDependency, depthMonotone⟩

end QAlgLib.SIGNALSHIFT
