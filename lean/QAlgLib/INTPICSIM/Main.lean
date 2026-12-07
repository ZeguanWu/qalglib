import QAlgLib.INTPICSIM.Lemma6
import QAlgLib.INTPICSIM.Bounds

/-!
# INTPICSIM: the main theorem
-/

namespace QAlgLib.INTPICSIM

/-- **The main theorem of item `INTPICSIM`**: LW18 Lemma 6 with its segments, query and qubit `O(·)`, and
(21). -/
theorem statement : Statement :=
  ⟨lemma6, segmentBound, queryBound, mBoundScale, qubitBound⟩

end QAlgLib.INTPICSIM
