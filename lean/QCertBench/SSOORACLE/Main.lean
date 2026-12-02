import QCertBench.SSOORACLE.Select
import QCertBench.SSOORACLE.MainWalk

/-!
# SSOORACLE: the main theorem (the frozen `Statement.lean`)

`statement : Statement := ⟨controlledSelect, startProgram⟩`. The controlled select and its inverse
are `Select.lean` (part 2); the start program is `Start.lean` (part 1).
-/

namespace QCertBench.SSOORACLE

/-- **The main theorem of item `SSOORACLE`** (the statement frozen on 2026-11-23). -/
theorem statement : Statement :=
  ⟨controlledSelect, startProgram⟩

end QCertBench.SSOORACLE
