import QCertBench.CLOCK.Tail

/-!
# CLOCK: the main theorem

`QCertBench.CLOCK.statement : Statement`: HHL (arXiv:0811.3171v3) (A1) and App. A3, the optimal
clock state. `Normalized` and `Amplitude` are in `Basic.lean`, `ClosedForm` (the derived (A31),
CLOCK-1) in `Closed.lean`, and `Tail` ((A32) on HHL's range) in `Tail.lean`.
-/

namespace QCertBench.CLOCK

/-- **HHL (A1), (A23), (A24)–(A31) as derived, and (A32) with its square.** -/
theorem statement : Statement :=
  ⟨normalized, amplitude, closedForm, tail⟩

end QCertBench.CLOCK
