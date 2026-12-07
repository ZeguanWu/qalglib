import QAlgLib.SSOTIME.Uniform
import QAlgLib.SSOTIME.Riemann
import QAlgLib.SSOTIME.Integrals
import QAlgLib.SSOTIME.Bounds

/-!
# SSOTIME: the main theorem

`statement : Statement` proves the frozen statement of item `SSOTIME` (library block `ssotime`):
* `uniformTimeClaim`, `times` (`Uniform.lean`): the uniform time, `⟨t^j⟩`, (26), (32), the expected total time of the
  independent draws, every run `≤ 2T`;
* `riemannParts`, `unimodalSum` (`Riemann.lean`): (27), (28), (29) for a general unimodal function (issue SSO-8);
* `integrals` (`Integrals.lean`): (30), (34);
* `invGapSum`, `timeBounds`, `stepSize`, `mainBounds` (`Bounds.lean`): (29), (33), (31), (35), the step size and
  (9), (12) with `C = 200` (issue SSO-4).
-/

namespace QAlgLib.SSOTIME

/-- **The statement of item `SSOTIME`**. -/
theorem statement : Statement :=
  ⟨uniformTimeClaim, times, riemannParts, unimodalSum, invGapSum, integrals, timeBounds, stepSize, mainBounds⟩

end QAlgLib.SSOTIME
